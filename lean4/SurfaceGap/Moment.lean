module
public import SurfaceGap.Dispersion
public import SurfaceGap.Expansion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Max
open Finset
open scoped Classical ComplexConjugate
@[expose] public section
namespace SurfaceGap
variable {I J X : Type*}

/-- Discrete weighted form of the square expansion after (32). Both
input sums may be complex, with no phase alignment assumption. -/
theorem fourthExpansion (s : Finset I) (t : Finset J) (rows : Finset X)
    (a : X → I → ℂ) (b : X → J → ℂ) (w : X → ℝ) :
    ∑ x ∈ rows, w x * ‖(∑ i ∈ s, a x i) * (∑ j ∈ t, b x j)‖^2 =
      ∑ p ∈ s ×ˢ t, ∑ q ∈ s ×ˢ t, ∑ x ∈ rows, w x *
        ((a x p.1 * b x p.2) * conj (a x q.1 * b x q.2)).re := by
  let z := fun (x : X) (p : I × J) => a x p.1 * b x p.2
  have prod (x : X) : (∑ i ∈ s, a x i) * (∑ j ∈ t, b x j) = ∑ p ∈ s ×ˢ t, z x p := by
    rw [sum_product,sum_mul]
    simp only [z,mul_sum]
  have cell (x : X) : ‖∑ p ∈ s ×ˢ t, z x p‖^2 =
      ∑ p ∈ s ×ˢ t, ∑ q ∈ s ×ˢ t, (z x p * conj (z x q)).re := by
    have e := congrArg Complex.re (Complex.mul_conj' (∑ p ∈ s ×ˢ t, z x p))
    rw [← Complex.ofReal_pow,Complex.ofReal_re,map_sum,sum_mul] at e
    simp only [mul_sum,Complex.re_sum] at e
    exact e.symm
  simp_rw [prod,cell,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- From a lower bound on the two-parent moment, a bound on each near
correlation, and an aggregate far-correlation budget, count partners. -/
theorem momentPartners (s : Finset I) (t : Finset J) (rows : Finset X)
    (a : X → I → ℂ) (b : X → J → ℂ) (w : X → ℝ)
    (value : I × J → ℝ) (δ cap tail mass : ℝ)
    (large : mass ≤ ∑ x ∈ rows, w x * ‖(∑ i ∈ s, a x i) * (∑ j ∈ t, b x j)‖^2)
    (near : ∀ p ∈ s ×ˢ t, ∀ q ∈ s ×ˢ t, |value p-value q| ≤ δ →
      (∑ x ∈ rows, w x * ((a x p.1*b x p.2)*conj (a x q.1*b x q.2)).re) ≤ cap)
    (far : (∑ p ∈ s ×ˢ t, ∑ q ∈ s ×ˢ t with ¬ |value p-value q| ≤ δ,
      ∑ x ∈ rows, w x * ((a x p.1*b x p.2)*conj (a x q.1*b x q.2)).re) ≤ tail) :
    mass - tail ≤ (∑ p ∈ s ×ˢ t,
      (((s ×ˢ t).filter fun q => |value p-value q| ≤ δ).card : ℝ)) * cap := by
  let S := s ×ˢ t
  let K := fun (p q : I × J) =>
    ∑ x ∈ rows, w x * ((a x p.1*b x p.2)*conj (a x q.1*b x q.2)).re
  let close := fun p q => |value p-value q| ≤ δ
  have step (p) (hp : p ∈ S) : ∑ q ∈ S, K p q ≤
      ((S.filter (close p)).card : ℝ)*cap + ∑ q ∈ S with ¬ close p q, K p q := by
    rw [← sum_filter_add_sum_filter_not S (close p) (K p)]
    apply add_le_add_left
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q hq => near p hp q (mem_filter.mp hq).1 (mem_filter.mp hq).2
  have total := sum_le_sum step
  rw [sum_add_distrib,← sum_mul] at total
  rw [fourthExpansion] at large
  exact sub_le_iff_le_add.mpr (large.trans (total.trans (add_le_add le_rfl far)))

/-- A maximal disjoint selection supplies real ball centers covering all
rich values. The radius doubles and no multiplicity is charged twice. -/
theorem richCover (s : Finset I) (value : I → ℝ) {δ : ℝ} (hd : 0 ≤ δ) (k : ℕ) :
    let rich := s.filter fun i => k ≤ (s.filter fun j => |value i-value j| ≤ δ).card
    cover (2*δ) (rich.image value) * k ≤ s.card := by
  intro rich
  let separated := fun S : Finset I =>
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2*δ < |value i-value j|
  let choices := rich.powerset.filter separated
  have empty : (∅ : Finset I) ∈ choices := by simp [choices,separated]
  obtain ⟨P,hP,maxP⟩ := exists_max_image choices card ⟨∅,empty⟩
  obtain ⟨sub,sep⟩ := mem_filter.mp hP
  have sub' := mem_powerset.mp sub
  have bound := partnerPacking s P value δ k sep
    (fun i hi => (mem_filter.mp (sub' hi)).2)
  have net (i) (hi : i ∈ rich) : ∃ j ∈ P, |value i-value j| ≤ 2*δ := by
    by_contra! none
    have nin : i ∉ P := by
      intro h
      have e := none i h
      rw [sub_self,abs_zero] at e
      linarith
    have more : insert i P ∈ choices := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi sub'),?_⟩
      intro x hx y hy ne
      rcases mem_insert.mp hx with ex|hx' <;> rcases mem_insert.mp hy with ey|hy'
      · exact (ne (ex.trans ey.symm)).elim
      · rw [ex]; exact none y hy'
      · rw [ey,abs_sub_comm]; exact none x hx'
      · exact sep x hx' y hy' ne
    have contra := maxP _ more
    rw [card_insert_of_notMem nin] at contra
    exact Nat.not_succ_le_self _ contra
  have cost : cover (2*δ) (rich.image value) ≤ P.card := by
    unfold cover
    apply Nat.cast_le.mpr
    refine le_trans (Nat.sInf_le ⟨P.image value,rfl,?_⟩) card_image_le
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,e⟩ := net i hi
    exact ⟨value j,mem_image_of_mem _ hj,e⟩
  exact (mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg k)).trans (by exact_mod_cast bound)

/-- Last step of the graph extraction with input spacing greater than
twice the tolerance. Use the actual image of the rich edges. -/
theorem richGraph (s t : Finset ℝ) (z δ : ℝ) (hd : 0 ≤ δ) (k : ℕ)
    (space : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → 2*δ < |u-v|) :
    let S := s ×ˢ t
    let value := fun p : ℝ × ℝ => p.1 + z*p.2
    let N := fun p => (S.filter fun q => |value p-value q| ≤ δ).card
    let E := S.filter fun p => k ≤ N p
    (∑ p ∈ S, N p) ≤ S.card*k + E.card*t.card ∧
      cover (2*δ) (E.image value)*k ≤ S.card := by
  intro S value N E
  refine ⟨?_,richCover S value hd k⟩
  have cap (p : ℝ × ℝ) : N p ≤ t.card := by
    let B := S.filter fun q => |value p-value q| ≤ δ
    have inj : Set.InjOn Prod.snd (B : Set (ℝ × ℝ)) := by
      rintro ⟨u,x⟩ h ⟨v,y⟩ h' eq
      change x = y at eq
      subst y
      obtain ⟨hu,du⟩ := mem_filter.mp h
      obtain ⟨hv,dv⟩ := mem_filter.mp h'
      have su := (mem_product.mp hu).1
      have sv := (mem_product.mp hv).1
      suffices u = v by rw [this]
      by_contra ne
      have far := space u su v sv ne
      change |value p - (u+z*x)| ≤ δ at du
      change |value p - (v+z*x)| ≤ δ at dv
      rcases abs_le.mp du with ⟨_,_⟩
      rcases abs_le.mp dv with ⟨_,_⟩
      exact far.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
    change B.card ≤ _
    rw [← card_image_of_injOn inj]
    apply card_le_card
    intro y hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact (mem_product.mp (mem_filter.mp hq).1).2
  have good : (∑ p ∈ E, N p) ≤ E.card*t.card := by
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s := E) fun p _ => cap p)
  have bad : (∑ p ∈ S with ¬ k ≤ N p, N p) ≤ S.card*k := by
    have h := sum_le_sum (s := S.filter fun p => ¬ k ≤ N p) (g := fun _ => k)
      (f := N) fun _ hp => (lt_of_not_ge (mem_filter.mp hp).2).le
    rw [sum_const,smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ (card_filter_le _ _))
  rw [← sum_filter_add_sum_filter_not S (fun p => k ≤ N p) N,add_comm]
  exact Nat.add_le_add bad good

end SurfaceGap
