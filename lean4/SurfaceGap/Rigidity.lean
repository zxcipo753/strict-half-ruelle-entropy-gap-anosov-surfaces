module
public import SurfaceGap.Law
open Filter Set Topology MeasureTheory
@[expose] public section
namespace SurfaceGap

theorem fullRise {f : ℝ → ℝ} {p : ℝ} (reg : Regular f)
    (lim : Tendsto (front f) (𝓝[>] 0) (𝓝 p)) (pos : 0 < p)
    (sat : Saturates f (min (p/2) (1/2))) : f 1 = 1 := by
  obtain ⟨fc,f0,mono,up⟩ := reg
  refine le_antisymm (by linarith [up 0 1 le_rfl (by norm_num) le_rfl]) ?_
  by_contra! low
  obtain ⟨a,ha,small,linear⟩ := continueNearZero (sub_pos.mpr low) fc mono up lim
    (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (min_le_right _ _) sat
  linarith [linear 1 ⟨ha.2.le,le_rfl⟩,mono ⟨le_rfl,by norm_num⟩
    ⟨ha.1.le,ha.2.le⟩ ha.1.le]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The unguarded saturation assumptions force the maximal mean. In fact the
forward path is almost surely either zero or the identity before using
the first short estimate. -/
theorem unguardedMean {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℝ}
    (f : Ω → ℝ → ℝ) (p q : Ω → ℝ) (t : ℕ → ℝ)
    (fi : Integrable (fun w => f w 1) μ)
    (fm : (∫ w, f w 1 ∂μ) = m)
    (pi' : Integrable p μ) (pm : (∫ w, p w ∂μ) = m)
    (ts : ∀ n, 0 < t n ∧ 2*t n < 1)
    (regular : ∀ᵐ w ∂μ, Regular (f w))
    (limits : ∀ᵐ w ∂μ, Tendsto (front (f w)) (𝓝[>] 0) (𝓝 (p w)) ∧
      Tendsto (back (f w)) (𝓝[>] 0) (𝓝 (q w)))
    (sat : ∀ᵐ w ∂μ, ∀ c : ℝ, 0 < c → c < p w → Saturates (f w) c)
    (short : ∀ n, Integrable (fun w => front (f w) (t n)) μ ∧
      Integrable (fun w => back (f w) (t n)) μ ∧ Integrable (fun w => front (f w) (2*t n)) μ ∧
      (∫ w, |front (f w) (t n) + back (f w) (t n) - 1| ∂μ) ≤
        4*(∫ w, |front (f w) (t n) - front (f w) (2*t n)| ∂μ) + 2*m - 1) :
    m = 1 := by
  have dom : p ≤ᵐ[μ] fun w => f w 1 := by
    filter_upwards [regular,limits,sat] with w reg lim rise
    have hf := reg
    rcases le_or_gt (p w) 0 with h|h
    · exact h.trans (hf.2.1 ▸ hf.2.2.1 ⟨le_rfl,by norm_num⟩
        ⟨by norm_num,le_rfl⟩ (by norm_num) : 0 ≤ f w 1)
    rw [fullRise hf lim.1 h (rise _ (lt_min (by linarith) (by norm_num))
      (lt_of_le_of_lt (min_le_left _ _) (by linarith)))]
    apply le_of_tendsto lim.1
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with x hx hx'
    exact (quotientBounds hf hx (le_of_lt hx')).1.2
  have same : ∀ᵐ w ∂μ, f w 1 = p w := by
    have nn : 0 ≤ᵐ[μ] fun w => f w 1 - p w := dom.mono fun _ h => sub_nonneg.mpr h
    exact ((integral_eq_zero_iff_of_nonneg_ae nn (fi.sub pi')).mp
      (by rw [integral_sub fi pi',fm,pm,sub_self])).mono fun _ h => sub_eq_zero.mp h
  have dich : ∀ᵐ w ∂μ, ∀ x ∈ Icc (0:ℝ) 1, f w x = 0 ∧ f w 1 = 0 ∨
      f w x = x ∧ f w 1 = 1 := by
    filter_upwards [regular,limits,sat,same] with w reg lim rise e
    have hf := reg
    intro x hx
    rcases le_or_gt (p w) 0 with h|h
    · have l := hf.2.2.1 ⟨le_rfl,by norm_num⟩ hx hx.1
      have u := hf.2.2.1 hx ⟨by norm_num,le_rfl⟩ hx.2
      left
      constructor <;> linarith [hf.2.1]
    have one := fullRise hf lim.1 h (rise _ (lt_min (by linarith) (by norm_num))
      (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
    right
    exact ⟨by linarith [hf.2.1,hf.2.2.2 0 x le_rfl hx.1 hx.2,
      hf.2.2.2 x 1 hx.1 hx.2 le_rfl],one⟩
  obtain ⟨ht,ht'⟩ := ts 0
  have vals : ∀ᵐ w ∂μ, |front (f w) (t 0) + back (f w) (t 0) - 1| = 1 ∧
      |front (f w) (t 0) - front (f w) (2*t 0)| = 0 := by
    filter_upwards [regular,dich] with w reg d
    have d1 := d (t 0) ⟨ht.le,by linarith⟩
    have d2 := d (2*t 0) ⟨by linarith,ht'.le⟩
    have d3 := d (1-t 0) ⟨by linarith,by linarith⟩
    rcases d1 with ⟨a,b⟩|⟨a,b⟩ <;> rcases d2 with ⟨c,e⟩|⟨c,e⟩ <;>
      rcases d3 with ⟨i,j⟩|⟨i,j⟩ <;> first | linarith | 
        simp [front,back,reg.2.1,a,b,c,i,ht.ne',show 2*t 0 ≠ 0 by positivity]
  have est := (short 0).2.2.2
  rw [integral_congr_ae (vals.mono fun _ h => h.1 : _ =ᵐ[μ] fun _ => (1:ℝ)),
    integral_congr_ae (vals.mono fun _ h => h.2 : _ =ᵐ[μ] fun _ => (0:ℝ))] at est
  simp only [integral_const,probReal_univ,one_smul] at est
  have cap : (∫ w, f w 1 ∂μ) ≤ ∫ _w, (1:ℝ) ∂μ := by
    apply integral_mono_ae fi (integrable_const _)
    filter_upwards [regular] with w h
    change f w 1 ≤ 1
    linarith [h.2.1,h.2.2.2 0 1 le_rfl (by norm_num) le_rfl]
  simp only [integral_const,probReal_univ,one_smul] at cap
  linarith

end SurfaceGap
