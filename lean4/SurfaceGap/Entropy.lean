module
public import SurfaceGap.Law

open Filter Set Topology MeasureTheory Real
@[expose] public section
namespace SurfaceGap
noncomputable section
open scoped Classical

/-- The independent code weights are used for counting, even when the
dynamical observations themselves are dependent. -/
theorem codeCount {I A : Type*} [Fintype I] [Fintype A] (p : I → A → ℝ)
    (pos : ∀ i j, 0 < p i j) (mass : ∀ i, ∑ j, p i j = 1)
    (S : Finset (I → A)) (B : ℝ)
    (cost : ∀ w ∈ S, ∑ i, -log (p i (w i)) ≤ B) : (S.card : ℝ) ≤ exp B := by
  have total : ∑ w : I → A, ∏ i, p i (w i) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ => A) p]
    simp [mass]
  have low : (S.card : ℝ)*exp (-B) ≤ ∑ w ∈ S, ∏ i, p i (w i) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro w hw
    have h := cost w hw
    rw [Finset.sum_neg_distrib] at h
    rw [← Real.log_prod (fun i _ => (pos i (w i)).ne')] at h
    exact (exp_le_exp.mpr (by linarith : -B ≤ log (∏ i, p i (w i)))).trans_eq
      (exp_log (Finset.prod_pos fun i _ => pos i _))
  have h := low.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun w _ _ => (Finset.prod_pos fun i _ => pos i (w i)).le)).trans_eq total)
  rwa [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos B)] at h

variable {Y : Type*} [MeasurableSpace Y]

def orbitName {k : ℕ} (G : Y → Y) (P : Y → Fin k) (n : ℕ) (y : Y) : Fin n → Fin k :=
  fun i => P (G^[i.val] y)

def blockEntropy {k : ℕ} (μ : Measure Y) (G : Y → Y) (P : Y → Fin k) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Fin k, let p := μ.real {y | orbitName G P n y = w}; -p * log p

/-- Finite-valued KS entropy in nats, characterized as a least upper bound.
Null cells contribute zero. -/
def IsKS (μ : Measure Y) (G : Y → Y) (h : ℝ) : Prop :=
  IsLUB {r : ℝ | ∃ (k : ℕ) (P : Y → Fin k), Measurable P ∧
    Tendsto (fun n : ℕ => blockEntropy μ G P n / n) atTop (𝓝 r)} h

variable {μ : Measure Y} [IsProbabilityMeasure μ] {G : Y → Y} {k : ℕ} {P : Y → Fin k}

theorem measurableName (hg : Measurable G) (hp : Measurable P) (n : ℕ) :
    Measurable (orbitName G P n) :=
  Measurable.of_eval fun i => hp.comp (hg.iterate i.val)

theorem cylinderMass (hg : Measurable G) (hp : Measurable P) (n : ℕ) :
    ∑ w : Fin n → Fin k, μ.real {y | orbitName G P n y = w} = 1 := by
  have h := sum_measureReal_preimage_singleton (μ := μ) (f := orbitName G P n)
    Finset.univ (fun w _ => (measurableName hg hp n) (measurableSet_singleton w))
  rw [Finset.coe_univ, preimage_univ] at h
  exact h.trans (by simp)

/-- A mass cap on tubes containing the respective name cells bounds the
actual partition entropy from below. Empty cells need no logarithm estimate. -/
theorem tubeBound (hg : Measurable G) (hp : Measurable P) (n : ℕ)
    (tube : (Fin n → Fin k) → Set Y) (B : ℝ)
    (inside : ∀ y, y ∈ tube (orbitName G P n y))
    (cap : ∀ w, μ.real (tube w) ≤ exp (-B)) :
    B ≤ blockEntropy μ G P n := by
  calc
    B = ∑ w : Fin n → Fin k, μ.real {y | orbitName G P n y = w} * B := by
      rw [← Finset.sum_mul, cylinderMass hg hp, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro w _
      let r := μ.real {y | orbitName G P n y = w}
      change r * B ≤ -r * log r
      have h : r ≤ exp (-B) := le_trans (measureReal_mono (by
        intro y hy
        change orbitName G P n y = w at hy
        exact hy ▸ inside y)) (cap w)
      rcases (show 0 ≤ r from measureReal_nonneg).eq_or_lt with e|hr
      · rw [← e]; simp
      have hl := (log_le_iff_le_exp hr).mpr h
      linarith [mul_le_mul_of_nonneg_left hl hr.le]

/-- Finite Shannon subadditivity, with both marginals computed from the joint table. -/
theorem jointEntropyLe {I J : Type*} [Fintype I] [Fintype J]
    (r : I → J → ℝ) (a : I → ℝ) (b : J → ℝ)
    (nn : ∀ i j, 0 ≤ r i j) (row : ∀ i, ∑ j, r i j = a i)
    (col : ∀ j, ∑ i, r i j = b j) (mass : ∑ j, b j = 1) :
    (∑ i, ∑ j, -r i j * log (r i j)) ≤
      (∑ i, -a i * log (a i)) + ∑ j, -b j * log (b j) := by
  have point (i : I) (j : J) : -r i j * log (r i j) ≤
      -(r i j * log (a i)) + -(r i j * log (b j)) + (a i * b j - r i j) := by
    have ha : r i j ≤ a i := (Finset.single_le_sum (f := r i)
      (fun x _ => nn i x) (Finset.mem_univ j)).trans_eq (row i)
    have hb : r i j ≤ b j := (Finset.single_le_sum (f := fun x => r x j)
      (fun x _ => nn x j) (Finset.mem_univ i)).trans_eq (col j)
    rcases (nn i j).eq_or_lt with h|h
    · have hz := mul_nonneg (h.trans_le ha) (h.trans_le hb)
      rw [← h]; linarith
    have ap := h.trans_le ha
    have bp := h.trans_le hb
    have est := log_le_sub_one_of_pos (div_pos (mul_pos ap bp) h)
    rw [log_div (mul_pos ap bp).ne' h.ne', log_mul ap.ne' bp.ne',
      le_sub_iff_add_le, le_div_iff₀ h] at est
    linarith
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => point i j
  have second : (∑ i, ∑ j, r i j * log (b j)) = ∑ j, b j * log (b j) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, col]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, row, mass, mul_one, sub_self, add_zero, second] at total
  simpa only [neg_mul, Finset.sum_neg_distrib] using total

theorem splitMass {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {X : Y → J} (hx : Measurable X) {s : Set Y} (hs : MeasurableSet s) :
    ∑ j, μ.real (s ∩ {y | X y = j}) = μ.real s := by
  let C := fun j => s ∩ {y | X y = j}
  have union : ⋃ j, C j = s := by ext y; simp [C]
  have dis : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.2.symm.trans hj.2)
  exact (measureReal_iUnion_fintype (μ := μ) dis
    (fun j => hs.inter (hx (measurableSet_singleton j)))).symm.trans (congrArg μ.real union)

theorem blockEntropySubadditive (hg : MeasurePreserving G μ μ) (hp : Measurable P) (m n : ℕ) :
    blockEntropy μ G P (m+n) ≤ blockEntropy μ G P m + blockEntropy μ G P n := by
  let X := orbitName G P m
  let Z := orbitName G P n
  let W := Z ∘ G^[m]
  have hx : Measurable X := measurableName hg.measurable hp m
  have hz : Measurable Z := measurableName hg.measurable hp n
  have hw : Measurable W := hz.comp (hg.iterate m).measurable
  let r := fun i j => μ.real ({y | X y = i} ∩ {y | W y = j})
  have split (y : Y) : orbitName G P (m+n) y = Fin.append (X y) (W y) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; rfl
    · rw [Fin.append_right]
      change P (G^[m+j.val] y) = P (G^[j.val] (G^[m] y))
      rw [Nat.add_comm, Function.iterate_add_apply]
  have joint : blockEntropy μ G P (m+n) = ∑ i, ∑ j, -r i j * log (r i j) := by
    unfold blockEntropy
    symm
    rw [← Fintype.sum_prod_type (fun a => -r a.1 a.2 * log (r a.1 a.2))]
    apply Fintype.sum_equiv (Fin.appendEquiv m n)
    rintro ⟨i,j⟩
    have cell : {y | orbitName G P (m+n) y = Fin.append i j} =
        {y | X y = i} ∩ {y | W y = j} := by
      ext y
      change orbitName G P (m+n) y = Fin.append i j ↔ X y = i ∧ W y = j
      rw [split]
      change Fin.appendEquiv m n (X y, W y) = Fin.appendEquiv m n (i,j) ↔ _
      rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    change -r i j * log (r i j) = -μ.real {y | orbitName G P (m+n) y = Fin.append i j} *
      log (μ.real {y | orbitName G P (m+n) y = Fin.append i j})
    rw [cell]
  rw [joint]
  refine jointEntropyLe r (fun i => μ.real {y | X y = i}) (fun j => μ.real {y | Z y = j})
    (fun _ _ => measureReal_nonneg) (fun i => splitMass hw (hx (measurableSet_singleton i)))
    ?_ (cylinderMass hg.measurable hp n)
  intro j
  have h : MeasurableSet {y | Z y = j} := hz (measurableSet_singleton j)
  rw [← (hg.iterate m).measureReal_preimage h.nullMeasurableSet]
  unfold r
  simp_rw [inter_comm _ {y | W y = j}]
  exact splitMass hx (hw (measurableSet_singleton j))

end
end SurfaceGap
