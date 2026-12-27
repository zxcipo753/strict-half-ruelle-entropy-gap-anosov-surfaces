module
public import SurfaceGap.Entropy
public import Mathlib.Analysis.Subadditive
open MeasureTheory Set Filter Topology Real
@[expose] public section
namespace SurfaceGap
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {G : Y → Y} {k : ℕ} {P : Y → Fin k}

theorem blockNonnegative (μ : Measure Y) [IsProbabilityMeasure μ] (G : Y → Y)
    (P : Y → Fin k) (n : ℕ) : 0 ≤ blockEntropy μ G P n := by
  apply Finset.sum_nonneg
  intro w _
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr measureReal_nonneg)
    (log_nonpos measureReal_nonneg ((measureReal_mono (subset_univ _)).trans_eq (by simp)))

theorem rateLimit (hg : MeasurePreserving G μ μ) (hp : Measurable P) :
    ∃ r : ℝ, Tendsto (fun n : ℕ => blockEntropy μ G P n / n) atTop (𝓝 r) ∧
      0 ≤ r ∧ ∀ n : ℕ, n ≠ 0 → r ≤ blockEntropy μ G P n / n := by
  have h : Subadditive (blockEntropy μ G P) := blockEntropySubadditive hg hp
  have hb : BddBelow (range fun n : ℕ => blockEntropy μ G P n / n) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (blockNonnegative μ G P n) (Nat.cast_nonneg n)
  exact ⟨h.lim,h.tendsto_lim hb,ge_of_tendsto (h.tendsto_lim hb)
    (Eventually.of_forall fun n => div_nonneg (blockNonnegative μ G P n) (Nat.cast_nonneg n)),
    fun _ hn => h.lim_le_div hb hn⟩

/-- For each fixed measurable code the entropy cost per symbol eventually
lies below any strict upper bound for the KS entropy. -/
theorem eventualBudget (hg : MeasurePreserving G μ μ) (hp : Measurable P)
    {h b : ℝ} (ks : IsKS μ G h) (hb : h < b) :
    ∀ᶠ n : ℕ in atTop, blockEntropy μ G P n / n < b := by
  obtain ⟨r,hr,_⟩ := rateLimit hg hp
  have le : r ≤ h := ks.1 ⟨k,P,hp,hr⟩
  exact hr.eventually (gt_mem_nhds (le.trans_lt hb))

/-- A sublinear loss in the mass exponent is harmless. Only an
unbounded subsequence of lengths with good tubes is needed. -/
theorem entropyMargin (hg : MeasurePreserving G μ μ) (hp : Measurable P)
    {h d e : ℝ} (ks : IsKS μ G h) (loss : ℕ → ℝ)
    (small : Tendsto (fun n : ℕ => loss n / n) atTop (𝓝 0))
    (caps : ∃ᶠ n : ℕ in atTop, ∃ tube : (Fin n → Fin k) → Set Y,
      (∀ y, y ∈ tube (orbitName G P n y)) ∧
      ∀ w, μ.real (tube w) ≤ exp (-((d/2+e)*n-loss n))) :
    d/2 + e ≤ h := by
  by_contra! low
  let b := (d/2+e+h)/2
  obtain ⟨n,⟨tube,inside,cap⟩,budget,error,hn⟩ := (caps.and_eventually
    ((eventualBudget hg hp ks (show h < b by unfold b; linarith)).and
    ((small.eventually (gt_mem_nhds (show (0:ℝ) < d/2+e-b by unfold b; linarith))).and
      (eventually_gt_atTop 0)))).exists
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have lower := tubeBound hg.measurable hp n tube _ inside cap
  have b1 := (div_lt_iff₀ hn').mp budget
  have b2 := (div_lt_iff₀ hn').mp error
  linarith

/-- The mass of each length-n word is the reference distribution.
A positive competing code pays at least that entropy, also on null words. -/
theorem codingCost (hg : Measurable G) (hp : Measurable P) (n : ℕ)
    (q : (Fin n → Fin k) → ℝ) (pos : ∀ w, 0 < q w) (total : ∑ w, q w = 1) :
    blockEntropy μ G P n ≤
      ∑ w, μ.real {y | orbitName G P n y = w} * (-log (q w)) := by
  let p := fun w => μ.real {y | orbitName G P n y = w}
  have step (w) : -p w * log (p w) ≤ p w * (-log (q w)) + (q w - p w) := by
    rcases (show 0 ≤ p w from measureReal_nonneg).eq_or_lt with hw|hw
    · rw [← hw]; linarith [pos w]
    have est := log_le_sub_one_of_pos (div_pos (pos w) hw)
    rw [log_div (pos w).ne' hw.ne',le_sub_iff_add_le,le_div_iff₀ hw] at est
    linarith
  have e := Finset.sum_le_sum (s := Finset.univ) fun w _ => step w
  have pm : ∑ w, p w = 1 := cylinderMass hg hp n
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,pm,total,sub_self,add_zero] at e
  exact e

end SurfaceGap
