module
public import SurfaceGap.Endpoint
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter Topology MeasureTheory
@[expose] public section
namespace SurfaceGap

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The two Schur exponents at complementary times give (20). -/
theorem reversal {f g : ℝ → ℝ}
    (eq : f 1 + g 1 = 1)
    (schur : ∀ t ∈ Icc (0:ℝ) 1, t ≤ g t + f 1 - f (1-t) ∧ t ≤ f t + g 1 - g (1-t)) :
    ∀ t ∈ Icc (0:ℝ) 1, g t = t - f 1 + f (1-t) := by
  intro t ht
  have h := (schur (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩).2
  rw [sub_sub_cancel] at h
  linarith [(schur t ht).1]

/-- Long coupling. Its two total costs have the same mean. -/
theorem longBound {F G : Ω → ℝ} {m : ℝ}
    (fi : Integrable F μ) (gi : Integrable G μ)
    (fm : ∫ w, F w ∂μ = m) (gm : ∫ w, G w ∂μ = m)
    (schur : ∀ᵐ w ∂μ, 1 ≤ F w + G w) :
    1/2 ≤ m ∧ (m ≤ 1/2 → ∀ᵐ w ∂μ, F w + G w = 1) := by
  have hi := (fi.add gi).sub (integrable_const (1:ℝ))
  have hn : 0 ≤ᵐ[μ] fun w => F w + G w - 1 := schur.mono fun _ h => sub_nonneg.mpr h
  have e : (∫ w, F w + G w - 1 ∂μ) = m+m-1 := by
    rw [integral_sub (f := fun w => F w + G w) (fi.add gi) (integrable_const _),integral_add fi gi,fm,gm]
    simp
  have b := integral_nonneg_of_ae hn
  refine ⟨by linarith,fun hm => ?_⟩
  exact ((integral_eq_zero_iff_of_nonneg_ae hn hi).mp (by linarith)).mono
    fun _ h => sub_eq_zero.mp h

/-- U and T are normalized initial and terminal increments. V is the
normalized short backward cost. This estimate does not require a coupling
common to different scales. -/
theorem shortEstimate {U T V : Ω → ℝ}
    (ui : Integrable U μ) (ti : Integrable T μ) (vi : Integrable V μ)
    (ineq : ∀ᵐ w ∂μ, 1 ≤ V w + T w) :
    (∫ w, |U w + T w - 1| ∂μ) ≤
      2*(∫ w, |V w - U w| ∂μ) + (∫ w, U w ∂μ) + (∫ w, T w ∂μ) - 1 := by
  have a := ((ui.add ti).sub (integrable_const (1:ℝ))).abs
  have b := (((vi.sub ui).abs.const_mul 2).add ui).add ti
  have h : (∫ w, |U w + T w - 1| ∂μ) ≤ ∫ w, 2*|V w-U w| + U w + T w - 1 ∂μ := by
    apply integral_mono_ae a (b.sub (integrable_const _))
    filter_upwards [ineq] with w hw
    change |U w + T w - 1| ≤ 2*|V w-U w| + U w + T w - 1
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (V w-U w),le_abs_self (V w-U w)]
  rw [integral_sub (f := fun w => 2*|V w-U w| + U w + T w) b (integrable_const _),integral_add (f := fun w => 2*|V w-U w| + U w) (((vi.sub ui).abs.const_mul 2).add ui) ti,
      integral_add (f := fun w => 2*|V w-U w|) ((vi.sub ui).abs.const_mul 2) ui,integral_const_mul] at h
  simpa using h

/-- For the short law (15) the absolute discrepancy is twice that of the
initial difference quotients at t and 2t. -/
theorem discrepancy (x y t : ℝ) (ht : 0 < t) :
    |x/t - (y-x)/t| = 2*|x/t - y/(2*t)| := by
  rw [← abs_of_pos (show (0:ℝ) < 2 by norm_num) |> fun h =>
    congrArg (fun z => z*|x/t - y/(2*t)|) h, ← abs_mul]
  congr 1
  field_simp
  ring

theorem endpointMatch {U T W : ℕ → Ω → ℝ} {p q : Ω → ℝ}
    (ui : ∀ n, Integrable (U n) μ) (ti : ∀ n, Integrable (T n) μ)
    (wi : ∀ n, Integrable (W n) μ)
    (pi' : Integrable p μ) (qi : Integrable q μ)
    (bounds : ∀ n, ∀ᵐ w ∂μ, U n w ∈ Icc (0:ℝ) 1 ∧ T n w ∈ Icc (0:ℝ) 1 ∧ W n w ∈ Icc (0:ℝ) 1)
    (limits : ∀ᵐ w ∂μ, Tendsto (fun n => U n w) atTop (𝓝 (p w)) ∧
      Tendsto (fun n => T n w) atTop (𝓝 (q w)) ∧ Tendsto (fun n => W n w) atTop (𝓝 (p w)))
    (short : ∀ n, (∫ w, |U n w + T n w - 1| ∂μ) ≤ 4*(∫ w, |U n w - W n w| ∂μ)) :
    ∀ᵐ w ∂μ, p w + q w = 1 := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n w => |U n w + T n w - 1|) (f := fun w => |p w+q w-1|)
    (fun _ => 1)
    (fun n => (((ui n).add (ti n)).sub (integrable_const (1:ℝ))).abs.aestronglyMeasurable)
    (integrable_const _) (by
      intro n
      filter_upwards [bounds n] with w hw
      rw [Real.norm_eq_abs,abs_abs,abs_le]
      rcases hw with ⟨⟨_,_⟩,⟨_,_⟩,_⟩
      constructor <;> linarith) (by
      filter_upwards [limits] with w hw
      exact ((hw.1.add hw.2.1).sub tendsto_const_nhds).abs)
  have k := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n w => |U n w - W n w|) (f := fun _ => (0:ℝ))
    (fun _ => 1) (fun n => ((ui n).sub (wi n)).abs.aestronglyMeasurable)
    (integrable_const _) (by
      intro n
      filter_upwards [bounds n] with w hw
      rw [Real.norm_eq_abs,abs_abs,abs_le]
      rcases hw with ⟨⟨_,_⟩,_,⟨_,_⟩⟩
      constructor <;> linarith) (by
      filter_upwards [limits] with w hw
      simpa using (hw.1.sub hw.2.2).abs)
  have up := le_of_tendsto_of_tendsto h (k.const_mul 4) (Eventually.of_forall short)
  simp only [integral_zero,mul_zero] at up
  have nonneg : 0 ≤ᵐ[μ] fun w => |p w+q w-1| := Eventually.of_forall fun _ => abs_nonneg _
  have zero := (integral_eq_zero_iff_of_nonneg_ae nonneg
    ((pi'.add qi).sub (integrable_const _)).abs).mp (le_antisymm up (integral_nonneg_of_ae nonneg))
  exact zero.mono fun _ h0 => sub_eq_zero.mp (abs_eq_zero.mp h0)

end SurfaceGap
