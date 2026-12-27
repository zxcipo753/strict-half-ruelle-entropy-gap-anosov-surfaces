module
public import SurfaceGap.Entropy
open MeasureTheory Finset Real
@[expose] public section
namespace SurfaceGap

/-- A separated set of trajectories in one initial chart. Distinguishability
at a sampled time is all we need from the Bowen diameter condition. -/
theorem orbitDispersion {Y : Type*} {n k : ℕ} (G : Y → Y) (P : Y → Fin k)
    (s : Finset Y) (p : Fin n → Fin k → ℝ) (pos : ∀ i j, 0 < p i j)
    (mass : ∀ i, ∑ j, p i j = 1)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ i : Fin n, P (G^[i.val] x) ≠ P (G^[i.val] y))
    (L u v ω : ℝ)
    (cost : ∀ x ∈ s, ∑ i : Fin n, -log (p i (P (G^[i.val] x))) ≤ L*(v-u+2*ω)) :
    (s.card : ℝ) ≤ exp (L*(v-u+2*ω)) := by
  have inj : Set.InjOn (orbitName G P n) s := by
    intro x hx y hy he
    by_contra h
    obtain ⟨i,hi⟩ := sep x hx y hy h
    exact hi (congrFun he i)
  rw [← card_image_of_injOn inj]
  apply codeCount p pos mass
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  exact cost x hx

theorem partnerPacking {I : Type*} [DecidableEq I] (allRows packed : Finset I)
    (value : I → ℝ) (δ : ℝ) (k : ℕ)
    (separated : ∀ i ∈ packed, ∀ j ∈ packed, i ≠ j → 2*δ < |value i - value j|)
    (many : ∀ i ∈ packed, k ≤ (allRows.filter fun j => |value i - value j| ≤ δ).card) :
    packed.card * k ≤ allRows.card := by
  let P := fun i => allRows.filter fun j => |value i - value j| ≤ δ
  have dis : (packed : Set I).PairwiseDisjoint P := by
    intro i hi j hj neq
    apply disjoint_left.mpr
    intro x hx hy
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    rw [abs_sub_comm] at b
    linarith [separated i hi j hj neq,abs_sub_le (value i) (value x) (value j)]
  have sub : packed.biUnion P ⊆ allRows := by
    intro x hx
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).1
  apply le_trans _ (card_le_card sub)
  rw [card_biUnion dis]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum many

/-- Transfer the two observable marginals from a separate short coupling.
No random variable V on the long probability space is required. -/
theorem shortTransfer {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure ν]
    (U T W : Ω → ℝ) (A B V : Λ → ℝ) (m : ℝ)
    (ai : Integrable A ν) (bi : Integrable B ν) (vi : Integrable V ν)
    (am : ∫ x, A x ∂ν = m) (bm : ∫ x, B x ∂ν = m)
    (ineq : ∀ᵐ x ∂ν, 1 ≤ V x + B x)
    (long : (∫ x, |A x+B x-1| ∂ν) = ∫ w, |U w+T w-1| ∂μ)
    (adjacent : (∫ x, |V x-A x| ∂ν) = 2*(∫ w, |U w-W w| ∂μ)) :
    (∫ w, |U w+T w-1| ∂μ) ≤ 4*(∫ w, |U w-W w| ∂μ) + 2*m - 1 := by
  have h := shortEstimate ai bi vi ineq
  rw [long,adjacent,am,bm] at h
  linarith

end SurfaceGap
