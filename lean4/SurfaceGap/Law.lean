module
public import SurfaceGap.Coupling

open Filter Set Topology MeasureTheory
@[expose] public section
namespace SurfaceGap
noncomputable section

def front (f : ℝ → ℝ) (t : ℝ) : ℝ := (f t - f 0)/t
def back (f : ℝ → ℝ) (t : ℝ) : ℝ := (f 1 - f (1-t))/t

def Regular (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ f 0 = 0 ∧ MonotoneOn f (Icc 0 1) ∧
  ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → f y - f x ≤ y - x

theorem quotientBounds {f : ℝ → ℝ} (h : Regular f) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    front f t ∈ Icc (0:ℝ) 1 ∧ back f t ∈ Icc (0:ℝ) 1 := by
  obtain ⟨_,_,hm,hl⟩ := h
  refine ⟨⟨div_nonneg (sub_nonneg.mpr (hm ⟨le_rfl,by norm_num⟩ ⟨ht.le,ht'⟩ ht.le)) ht.le,
    (div_le_iff₀ ht).mpr (by linarith [hl 0 t le_rfl ht.le ht'])⟩,?_,?_⟩
  · exact div_nonneg (sub_nonneg.mpr (hm ⟨by linarith,by linarith⟩
      ⟨by norm_num,le_rfl⟩ (by linarith))) ht.le
  · exact (div_le_iff₀ ht).mpr (by linarith [hl (1-t) 1 (by linarith) (by linarith) le_rfl])

theorem terminalSlope {f : ℝ → ℝ} {p q : ℝ}
    (fc : Continuous f) (mono : MonotoneOn f (Icc 0 1))
    (upper : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → f y - f x ≤ y - x)
    (hp : Tendsto (fun t => (f t - f 0) / t) (𝓝[>] 0) (𝓝 p))
    (hq : Tendsto (fun t => (f 1 - f (1-t)) / t) (𝓝[>] 0) (𝓝 q))
    (pos : 0 < p) (sat : Saturates f (min (p/2) (1/2))) : q = 1 := by
  let c := min (p/2) (1/2)
  have cl : c < p := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨a,ha,linear⟩ := continueToOne fc mono upper hp cl (min_le_right _ _) sat
  apply tendsto_nhds_unique hq
  apply tendsto_const_nhds.congr'
  filter_upwards [show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.mpr ha.2))] with t ht h
  change t < 1 - a at h
  apply (eq_div_iff ht.ne').mpr
  linarith [linear 1 ⟨ha.2.le,le_rfl⟩,linear (1-t) ⟨by linarith,by linarith⟩]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Diagnostic for the unguarded saturation test. Under these hypotheses
`unguardedMean` in the rigidity module gives the stronger conclusion m = 1. -/
theorem strictMean {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℝ}
    (f g : Ω → ℝ → ℝ) (p q : Ω → ℝ) (t : ℕ → ℝ)
    (fi : Integrable (fun w => f w 1) μ) (gi : Integrable (fun w => g w 1) μ)
    (fm : (∫ w, f w 1 ∂μ) = m) (gm : (∫ w, g w 1 ∂μ) = m)
    (pi' : Integrable p μ) (qi : Integrable q μ) (pm : (∫ w, p w ∂μ) = m)
    (t0 : Tendsto t atTop (𝓝[>] 0)) (ts : ∀ n, 0 < t n ∧ 2*t n < 1)
    (regular : ∀ᵐ w ∂μ, Regular (f w) ∧ Regular (g w))
    (schur : ∀ᵐ w ∂μ, ∀ u ∈ Icc (0:ℝ) 1, u ≤ g w u + f w 1 - f w (1-u) ∧
      u ≤ f w u + g w 1 - g w (1-u))
    (limits : ∀ᵐ w ∂μ, Tendsto (front (f w)) (𝓝[>] 0) (𝓝 (p w)) ∧
      Tendsto (back (f w)) (𝓝[>] 0) (𝓝 (q w)))
    (sat : ∀ᵐ w ∂μ, ∀ c : ℝ, 0 < c → c < p w → Saturates (f w) c)
    (short : ∀ n, Integrable (fun w => front (f w) (t n)) μ ∧
      Integrable (fun w => back (f w) (t n)) μ ∧ Integrable (fun w => front (f w) (2*t n)) μ ∧
      (∫ w, |front (f w) (t n) + back (f w) (t n) - 1| ∂μ) ≤
        4*(∫ w, |front (f w) (t n) - front (f w) (2*t n)| ∂μ) + 2*m - 1) :
    1/2 < m := by
  have hl : ∀ᵐ w ∂μ, 1 ≤ f w 1 + g w 1 := by
    filter_upwards [regular, schur] with w reg h
    have e := (h 1 ⟨by norm_num,le_rfl⟩).1
    rw [sub_self,reg.1.2.1] at e
    linarith
  have lower := (longBound fi gi fm gm hl).1
  by_contra! low
  have t2 : Tendsto (fun n => 2*t n) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => mul_pos (by norm_num) (ts n).1⟩
    simpa using (tendsto_nhdsWithin_iff.mp t0).1.const_mul 2
  have eq := endpointMatch (U := fun n w => front (f w) (t n))
    (T := fun n w => back (f w) (t n)) (W := fun n w => front (f w) (2*t n))
    (fun n => (short n).1) (fun n => (short n).2.1) (fun n => (short n).2.2.1) pi' qi
    (by
      intro n
      filter_upwards [regular] with w h
      obtain ⟨a,b⟩ := ts n
      obtain ⟨u,v⟩ := quotientBounds h.1 a (by linarith)
      exact ⟨u,v,(quotientBounds h.1 (by linarith : 0 < 2*t n) b.le).1⟩)
    (by
      filter_upwards [limits] with w h
      exact ⟨h.1.comp t0,h.2.comp t0,h.1.comp t2⟩)
    (fun n => by linarith [(short n).2.2.2])
  have sign : p ≤ᵐ[μ] 0 := by
    filter_upwards [regular,limits,sat,eq] with w reg lim rise e
    change p w ≤ 0
    by_contra! pos
    have hf := reg.1
    have final := terminalSlope hf.1 hf.2.2.1 hf.2.2.2 lim.1 lim.2 pos
      (rise _ (lt_min (by linarith) (by norm_num)) (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
    linarith
  linarith [integral_nonpos_of_ae sign]

end
end SurfaceGap
