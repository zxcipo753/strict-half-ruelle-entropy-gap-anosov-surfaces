module
public import SurfaceGap.Rates
open Filter MeasureTheory Topology Set Real
open scoped Classical
@[expose] public section
namespace SurfaceGap

/-- Compare the two marginal entropies of a joint table using the
number of possible first coordinates in each nonempty column. -/
theorem fiberEntropy {I J : Type*} [Fintype I] [Fintype J]
    (r : I → J → ℝ) (p : I → ℝ) (q : J → ℝ) (K : ℕ) (hk : 0 < K)
    (nn : ∀ i j, 0 ≤ r i j) (row : ∀ i, ∑ j, r i j = p i)
    (col : ∀ j, ∑ i, r i j = q j) (mass : ∑ j, q j = 1)
    (count : ∀ j, (Finset.univ.filter fun i => 0 < r i j).card ≤ K) :
    (∑ i, -p i * log (p i)) ≤ (∑ j, -q j * log (q j)) + log K := by
  have kp : (0:ℝ) < K := by exact_mod_cast hk
  have cell (i) (j) : -(r i j * log (p i)) ≤
      -(r i j * log (q j)) + r i j * log K +
        ((if 0 < r i j then q j/K else 0) - r i j) := by
    rcases (nn i j).eq_or_lt with z|h
    · simp [← z]
    rw [ite_eq_left h]
    have hp : r i j ≤ p i := (Finset.single_le_sum (f := r i)
      (fun x _ => nn i x) (Finset.mem_univ j)).trans_eq (row i)
    have hq : r i j ≤ q j := (Finset.single_le_sum (f := fun x => r x j)
      (fun x _ => nn x j) (Finset.mem_univ i)).trans_eq (col j)
    have pos := div_pos (h.trans_le hq) kp
    have e := log_le_sub_one_of_pos (div_pos pos h)
    rw [log_div pos.ne' h.ne',log_div (h.trans_le hq).ne' kp.ne',
      le_sub_iff_add_le,le_div_iff₀ h] at e
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_log h hp) h.le]
  have per (j) : ∑ i, -(r i j * log (p i)) ≤ -q j * log (q j) + q j * log K := by
    have e := Finset.sum_le_sum (s := Finset.univ) fun i _ => cell i j
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, Finset.sum_neg_distrib,← Finset.sum_mul,← Finset.sum_mul,col,← Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul] at e
    have qn : 0 ≤ q j := (Finset.sum_nonneg (fun i _ => nn i j)).trans_eq (col j)
    have loss := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count j) :
      (((Finset.univ.filter fun i => 0 < r i j).card) : ℝ) ≤ K) (div_nonneg qn kp.le)
    rw [mul_div_cancel₀ _ kp.ne'] at loss
    rw [Finset.sum_neg_distrib]
    linarith
  have sum := Finset.sum_le_sum (s := Finset.univ) fun j _ => per j
  rw [Finset.sum_comm,Finset.sum_add_distrib,← Finset.sum_mul,mass,one_mul] at sum
  simp_rw [Finset.sum_neg_distrib,← Finset.sum_mul,row] at sum
  simpa only [neg_mul,Finset.sum_neg_distrib] using sum

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {G : Y → Y} {k l : ℕ} {P : Y → Fin k} {Q : Y → Fin l}

/-- The names are taken on the same probability space, so the second
observable can be a pullback from a factor. The hypothesis counts
possible names over each finite observed word, not over each point. -/
theorem nameComparison (hg : Measurable G) (hp : Measurable P) (hq : Measurable Q)
    (n K : ℕ) (hk : 0 < K)
    (count : ∀ v : Fin n → Fin l,
      (Finset.univ.filter fun u => ∃ y, orbitName G P n y = u ∧ orbitName G Q n y = v).card ≤ K) :
    blockEntropy μ G P n ≤ blockEntropy μ G Q n + log K := by
  let X := orbitName G P n
  let Z := orbitName G Q n
  have hx : Measurable X := measurableName hg hp n
  have hz : Measurable Z := measurableName hg hq n
  let r := fun u v => μ.real ({y | X y = u} ∩ {y | Z y = v})
  refine fiberEntropy r (fun u => μ.real {y | X y = u}) (fun v => μ.real {y | Z y = v})
    K hk (fun _ _ => measureReal_nonneg)
    (fun u => splitMass hz (hx (measurableSet_singleton u))) ?_ (cylinderMass hg hq n) ?_
  · intro v
    unfold r
    simp_rw [inter_comm _ {y | Z y = v}]
    exact splitMass hx (hz (measurableSet_singleton v))
  intro v
  apply le_trans _ (count v)
  apply Finset.card_le_card
  intro u hu
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have pos := (Finset.mem_filter.mp hu).2
  by_contra none
  have empty : {y | X y = u} ∩ {y | Z y = v} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun y hy => none ⟨y,hy.1,hy.2⟩
  simp [r,empty] at pos

theorem rateComparison (hg : MeasurePreserving G μ μ) (hp : Measurable P)
    (hq : Measurable Q) (K : ℕ → ℕ) (hk : ∀ n, 0 < K n)
    (slow : Tendsto (fun n : ℕ => log (K n) / n) atTop (𝓝 0))
    (count : ∀ n, ∀ v : Fin n → Fin l,
      (Finset.univ.filter fun u => ∃ y, orbitName G P n y = u ∧ orbitName G Q n y = v).card ≤ K n) :
    ∃ r s : ℝ, Tendsto (fun n : ℕ => blockEntropy μ G P n / n) atTop (𝓝 r) ∧
      Tendsto (fun n : ℕ => blockEntropy μ G Q n / n) atTop (𝓝 s) ∧ r ≤ s := by
  obtain ⟨r,hr,_⟩ := rateLimit hg hp
  obtain ⟨s,hs,_⟩ := rateLimit hg hq
  refine ⟨r,s,hr,hs,?_⟩
  have h := le_of_tendsto_of_tendsto hr (hs.add slow) (Eventually.of_forall fun n => by
    dsimp only
    rw [← add_div]
    exact div_le_div_of_nonneg_right (nameComparison hg.measurable hp hq n (K n) (hk n) (count n))
      (Nat.cast_nonneg n))
  simpa using h

end SurfaceGap
