module
public import SurfaceGap.Dispersion
open Filter Set Topology MeasureTheory
@[expose] public section
namespace SurfaceGap

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ}

theorem marginalIntegral {A : Λ → Ω} (ma : MeasurePreserving A ν μ)
    {U : Ω → ℝ} (ui : Integrable U μ) :
    (∫ x, U (A x) ∂ν) = ∫ w, U w ∂μ := by
  rw [← ma.map_eq] at ui ⊢
  exact (integral_map ma.measurable.aemeasurable ui.aestronglyMeasurable).symm

/-- Equation (15) as equality of pushforwards of the two normalized
coordinates. V is only defined on the short space. -/
theorem shortFromLaw [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (U T W : Ω → ℝ)
    (A : Λ → Ω) (V : Λ → ℝ) (m : ℝ)
    (ui : Integrable U μ) (ti : Integrable T μ) (wi : Integrable W μ)
    (um : ∫ x, U x ∂μ = m) (tm : ∫ x, T x ∂μ = m)
    (ma : MeasurePreserving A ν μ) (vi : Integrable V ν)
    (ineq : ∀ᵐ x ∂ν, 1 ≤ V x + T (A x))
    (law : ν.map (fun x => (U (A x), V x)) =
      μ.map (fun w => (2*W w - U w, U w))) :
    (∫ w, |U w+T w-1| ∂μ) ≤ 4*(∫ w, |U w-W w| ∂μ) + 2*m - 1 := by
  have ai := ma.integrable_comp_of_integrable ui
  have bi := ma.integrable_comp_of_integrable ti
  refine shortTransfer U T W (U ∘ A) (T ∘ A) V m ai bi vi
    ((marginalIntegral ma ui).trans um) ((marginalIntegral ma ti).trans tm) ineq
    (marginalIntegral ma (((ui.add ti).sub (integrable_const (1:ℝ))).abs)) ?_
  let d := fun z : ℝ × ℝ => |z.2-z.1|
  have md : Measurable d := continuous_abs.measurable.comp (measurable_snd.sub measurable_fst)
  have h1 : AEMeasurable (fun x => (U (A x), V x)) ν :=
    ai.aemeasurable.prodMk vi.aemeasurable
  have h2 : AEMeasurable (fun w => (2*W w - U w, U w)) μ :=
    ((wi.const_mul 2).sub ui).aemeasurable.prodMk ui.aemeasurable
  change (∫ x, d (U (A x), V x) ∂ν) = _
  rw [← integral_map h1 md.aestronglyMeasurable,law,
    integral_map h2 md.aestronglyMeasurable,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  change |U w - (2*W w-U w)| = 2*|U w-W w|
  rw [show U w - (2*W w-U w) = 2*(U w-W w) by ring,abs_mul,abs_of_pos zero_lt_two]

theorem reverseDerivative {f g : ℝ → ℝ} {q : ℝ} (hg : g 0 = 0)
    (rev : ∀ t ∈ Icc (0:ℝ) 1, g t = t - f 1 + f (1-t))
    (lim : Tendsto (back f) (𝓝[>] 0) (𝓝 q)) :
    Tendsto (front g) (𝓝[>] 0) (𝓝 (1-q)) := by
  apply (tendsto_const_nhds.sub lim).congr'
  filter_upwards [show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht ht'
  unfold front back
  rw [hg,rev t ⟨ht.le,le_of_lt ht'⟩]
  field_simp
  ring

/-- Select a pair satisfying (20) and (21) on any prescribed full-measure
event. The proof uses no expansion or saturation hypothesis. -/
theorem selectPair {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℝ}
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
    (short : ∀ n, Integrable (fun w => front (f w) (t n)) μ ∧
      Integrable (fun w => back (f w) (t n)) μ ∧ Integrable (fun w => front (f w) (2*t n)) μ ∧
      (∫ w, |front (f w) (t n) + back (f w) (t n) - 1| ∂μ) ≤
        4*(∫ w, |front (f w) (t n) - front (f w) (2*t n)| ∂μ) + 2*m - 1)
    (event : Set Ω) (full : ∀ᵐ w ∂μ, w ∈ event) (low : m ≤ 1/2) :
    m = 1/2 ∧ ∃ w ∈ event, Regular (f w) ∧ Regular (g w) ∧
      f w 1 + g w 1 = 1 ∧ (∀ u ∈ Icc (0:ℝ) 1, g w u = u - f w 1 + f w (1-u)) ∧
      0 < p w ∧ Tendsto (front (f w)) (𝓝[>] 0) (𝓝 (p w)) ∧
      Tendsto (front (g w)) (𝓝[>] 0) (𝓝 (p w)) ∧
      Tendsto (back (f w)) (𝓝[>] 0) (𝓝 (1-p w)) := by
  have hl : ∀ᵐ w ∂μ, 1 ≤ f w 1 + g w 1 := by
    filter_upwards [regular, schur] with w reg h
    have e := (h 1 ⟨by norm_num,le_rfl⟩).1
    rw [sub_self,reg.1.2.1] at e
    linarith
  have lower := (longBound fi gi fm gm hl).1
  refine ⟨le_antisymm low lower,?_⟩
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
  have pair := (longBound fi gi fm gm hl).2 low
  by_contra no
  have sign : p ≤ᵐ[μ] 0 := by
    filter_upwards [full,regular,schur,limits,pair,eq] with w hw reg h lim e match'
    change p w ≤ 0
    by_contra! pos
    have rev := reversal e h
    have dg := reverseDerivative reg.2.2.1 rev lim.2
    rw [show 1 - q w = p w by linarith] at dg
    exact no ⟨w,hw,reg.1,reg.2,e,rev,pos,lim.1,dg,
      by rw [show 1 - p w = q w by linarith]; exact lim.2⟩
  linarith [integral_nonpos_of_ae sign]

/-- The short laws and a mean at most one half produce one pair and one
interval on its forward path where the offset bounds hold but full rise fails.
No expansion hypothesis is imposed on the event or the paths. -/
theorem couplingObstruction {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℝ}
    (f g : Ω → ℝ → ℝ) (p q : Ω → ℝ) (t : ℕ → ℝ)
    (fi : Integrable (fun w => f w 1) μ) (gi : Integrable (fun w => g w 1) μ)
    (fm : (∫ w, f w 1 ∂μ) = m) (gm : (∫ w, g w 1 ∂μ) = m)
    (pi' : Integrable p μ) (qi : Integrable q μ)
    (t0 : Tendsto t atTop (𝓝[>] 0)) (ts : ∀ n, 0 < t n ∧ 2*t n < 1)
    (regular : ∀ᵐ w ∂μ, Regular (f w) ∧ Regular (g w))
    (schur : ∀ᵐ w ∂μ, ∀ u ∈ Icc (0:ℝ) 1, u ≤ g w u + f w 1 - f w (1-u) ∧
      u ≤ f w u + g w 1 - g w (1-u))
    (limits : ∀ᵐ w ∂μ, Tendsto (front (f w)) (𝓝[>] 0) (𝓝 (p w)) ∧
      Tendsto (back (f w)) (𝓝[>] 0) (𝓝 (q w)))
    (ν : ℕ → Measure Λ) [∀ n, IsProbabilityMeasure (ν n)]
    (A : ℕ → Λ → Ω) (V : ℕ → Λ → ℝ)
    (integrable : ∀ n, Integrable (fun w => front (f w) (t n)) μ ∧
      Integrable (fun w => back (f w) (t n)) μ ∧ Integrable (fun w => front (f w) (2*t n)) μ)
    (means : ∀ n, (∫ w, front (f w) (t n) ∂μ) = m ∧ (∫ w, back (f w) (t n) ∂μ) = m)
    (ma : ∀ n, MeasurePreserving (A n) (ν n) μ) (vi : ∀ n, Integrable (V n) (ν n))
    (ineq : ∀ n, ∀ᵐ x ∂ν n, 1 ≤ V n x + back (f (A n x)) (t n))
    (law : ∀ n, (ν n).map (fun x => (front (f (A n x)) (t n), V n x)) =
      μ.map (fun w => (2*front (f w) (2*t n) - front (f w) (t n), front (f w) (t n))))
    (event : Set Ω) (full : ∀ᵐ w ∂μ, w ∈ event)
    (low : m ≤ 1/2) :
    m = 1/2 ∧ ∃ w ∈ event, Regular (f w) ∧ Regular (g w) ∧
      f w 1 + g w 1 = 1 ∧ (∀ u ∈ Icc (0:ℝ) 1, g w u = u - f w 1 + f w (1-u)) ∧
      0 < p w ∧ Tendsto (front (f w)) (𝓝[>] 0) (𝓝 (p w)) ∧
      Tendsto (front (g w)) (𝓝[>] 0) (𝓝 (p w)) ∧
      Tendsto (back (f w)) (𝓝[>] 0) (𝓝 (1-p w)) ∧
      ∃ a l : ℝ, 0 < l ∧ 2*l < a ∧ a + 5*l < 1 ∧
        (∀ u ∈ Icc 0 l, min (p w/2) (1/2) * u ≤ f w (a+u) - f w a) ∧
        f w (a+l) - f w a < l := by
  have pm : (∫ w, p w ∂μ) = m := by
    have conv := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n w => front (f w) (t n)) (f := p) (fun _ => 1)
      (fun n => (integrable n).1.aestronglyMeasurable) (integrable_const _)
      (by
        intro n
        filter_upwards [regular] with w h
        obtain ⟨a,b⟩ := ts n
        have bd := (quotientBounds h.1 a (by linarith)).1
        rw [Real.norm_eq_abs, abs_of_nonneg bd.1]
        exact bd.2)
      (by
        filter_upwards [limits] with w h
        exact h.1.comp t0)
    exact tendsto_nhds_unique conv (tendsto_const_nhds.congr' (Eventually.of_forall
      fun n => (means n).1.symm))
  obtain ⟨eq,w,hw,hf,hg,sum,rev,pos,df,dg,db⟩ := selectPair f g p q t fi gi fm gm pi' qi
    pm t0 ts regular schur limits (fun n => by
      obtain ⟨ui,ti,wi⟩ := integrable n
      exact ⟨ui,ti,wi,shortFromLaw _ _ _ (A n) (V n) m ui ti wi
        (means n).1 (means n).2 (ma n) (vi n) (ineq n) (law n)⟩) event full low
  refine ⟨eq,w,hw,hf,hg,sum,rev,pos,df,dg,db,?_⟩
  by_contra no
  have sat : Saturates (f w) (min (p w/2) (1/2)) := by
    intro a l hl ha hb offsets
    have upper := hf.2.2.2 a (a+l) (by linarith) (by linarith) (by linarith)
    refine le_antisymm (by linarith) (le_of_not_gt ?_)
    exact fun fail => no ⟨a,l,hl,ha,hb,offsets,fail⟩
  have final := terminalSlope hf.1 hf.2.2.1 hf.2.2.2 df db pos sat
  linarith

end SurfaceGap
