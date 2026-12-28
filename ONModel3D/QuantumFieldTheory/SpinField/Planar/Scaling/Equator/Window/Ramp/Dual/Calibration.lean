module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Posterior
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Evaluation of the neighbour information of a single noisy
site. Rescaling the observation returns the physical noise convention
used by the posterior comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.White

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual

open LayerBridge.Exterior (read continuous_read)
open scoped ENNReal

variable {ν : Channel.State} {X : ℝ} {i : Site}

private theorem integral_spin (hν : IsFreeBoundaryState betaChi ν)
    (i : Site) (σ : Channel.Field) {F : Channel.Field → ℝ} (hf : Measurable F)
    (h : ∀ τ ζ, τ i = ζ i → F τ = F ζ) :
    (∫ τ, F τ ∂ν.toMeasure) = ∫ η, F (fillRegion {i} σ η) *
      windowDensity 2 {i} (betaChi,ν) η ∂reference 2 {i} := by
  let G := fun η => F (fillRegion {i} σ η)
  have hm : Measurable G := hf.comp (continuous_fill {i} σ).measurable
  refine Eq.trans ?_ (integral_window (resamplesWindow_of_gibbs (free_isGibbs hν) {i}) hm)
  exact integral_congr_ae (ae_of_all _ fun τ => h τ _ (by simp [fillRegion]))

private theorem single (hν : IsFreeBoundaryState betaChi ν)
    (X : ℝ) (j : Tag) (p : Sample) :
    density ν X {j.1} ∅ {j} p =
      ∫ τ, Real.exp (entry X j (τ,p.2)) ∂ν.toMeasure := by
  have hm : Measurable (fun τ : Channel.Field => Real.exp (entry X j (τ,p.2))) := by
    have hk : Measurable (fun τ : Channel.Field => (τ,p.2)) :=
      measurable_id.prodMk measurable_const
    have he := ((measurable_entry X j).comp hk).exp
    simpa only [Function.comp_def] using he
  have he := integral_spin hν j.1 p.1 (F := fun τ => Real.exp (entry X j (τ,p.2))) hm
    (fun τ ζ ht => congrArg Real.exp
      (entry_on (X := X) (j := j) (x := (τ,p.2)) (y := (ζ,p.2)) ht rfl))
  rw [he, density, sdiff_empty]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [weight, sum_singleton, Budget.actual, fill, Layer.fill_read]
  exact mul_comm _ _

private theorem complement (i : Site) : neighborhood {i} \ boundary i = {i} := by
  have he : boundary i ∪ {i} = neighborhood {i} := by
    rw [boundary, union_comm, union_sdiff_of_subset (subset_neighborhood _)]
  calc
    _ = (boundary i ∪ {i}) \ boundary i := congrArg (· \ boundary i) he.symm
    _ = {i} := (union_sdiff_left _ _).trans (sdiff_eq_self_of_disjoint disjoint_sdiff)

private theorem factor (hν : IsFreeBoundaryState betaChi ν)
    (i : Site) (σ : Channel.Field) (η : Pattern 2 {i}) :
    Budget.actual ν (neighborhood {i}) (fillRegion {i} σ η) =
      Budget.actual ν (boundary i) σ * conditionalDensity betaChi {i} σ η := by
  have hu : boundary i ⊆ neighborhood {i} := sdiff_subset
  have hh : neighborhood (neighborhood {i} \ boundary i) ⊆ neighborhood {i} := by
    rw [complement]
  have he : read (boundary i) (fillRegion {i} σ η) = read (boundary i) σ := by
    funext x
    have hx := (mem_sdiff.mp x.property).2
    simp only [LayerBridge.Exterior.read, fillRegion, dite_eq_right hx]
  unfold Budget.actual
  rw [Layer.Ramp.marginal hν hu hh, complement, Layer.density_fill, he]

private theorem with_neighbors (hν : IsFreeBoundaryState betaChi ν)
    (X : ℝ) (j : Tag) (p : Sample) :
    density ν X (neighborhood {j.1}) (boundary j.1) {j} p =
      Budget.actual ν (boundary j.1) p.1 * ∫ τ, Real.exp (Channel.logRatio ν j.1 p.1 τ) *
        Real.exp (entry X j (τ,p.2)) ∂ν.toMeasure := by
  let F := fun τ : Channel.Field => Real.exp (Channel.logRatio ν j.1 p.1 τ) *
    Real.exp (entry X j (τ,p.2))
  have hm : Measurable F := (Channel.continuous_ratio_right ν j.1 p.1).measurable.exp.mul
    (((measurable_entry X j).comp (measurable_id.prodMk measurable_const)).exp)
  have hs (τ ζ : Channel.Field) (ht : τ j.1 = ζ j.1) : F τ = F ζ := by
    have he : read {j.1} τ = read {j.1} ζ := by
      funext i
      change τ i.val = ζ i.val
      rw [mem_singleton.mp i.property, ht]
    unfold F Channel.logRatio Channel.localLog Channel.marginalLog
    rw [he, entry_on (x := (τ,p.2)) (y := (ζ,p.2)) (j := j) ht rfl]
  have h := integral_spin hν j.1 p.1 hm hs
  change _ = _ * ∫ τ, F τ ∂ν.toMeasure
  rw [h, density, complement, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [weight, sum_singleton, fill, factor hν, F, Channel.logRatio,
    Channel.localLog, Channel.marginalLog, Layer.fill_read, Real.exp_sub,
    Real.exp_log (conditionalDensity_pos _ _ _ _), Real.exp_log (windowDensity_pos _ _ _)]
  have hh := (windowDensity_pos betaChi ν η).ne'
  field_simp

private theorem scaled_pdf {a t : ℝ} (ht : 0 < t) (ha : t * a = 1)
    (u z : Channel.Vector) :
    Heat.pdf t u (t • z) = Heat.pdf t 0 (t • z) * Real.exp (score (a • u) z) := by
  have ht' : a = t⁻¹ := (inv_eq_of_mul_eq_one_right ha).symm
  subst a
  unfold score Heat.pdf
  rw [Real.exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  simp only [ProbabilityTheory.gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg t),
    Pi.zero_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

private theorem post_integral (ν : Channel.State) (X : ℝ) (j : Tag) (p : Sample)
    {t : ℝ} (ht : 0 < t) (ha : t * Real.sqrt (j.2 / X) = 1) (f : Channel.Field → ℝ) :
    (∫ τ, f τ ∂Heat.post ν.toMeasure (Channel.signal j.1) t (t • p.2 j)) =
      (∫ τ, f τ * Real.exp (entry X j (τ,p.2)) ∂ν.toMeasure) /
        ∫ τ, Real.exp (entry X j (τ,p.2)) ∂ν.toMeasure := by
  let a := Heat.pdf t 0 (t • p.2 j)
  have hp : a ≠ 0 := (Heat.pdf_pos ht _ _).ne'
  have he (σ : Channel.Field) :
      Heat.pdf t (Channel.signal j.1 σ) (t • p.2 j) = a * Real.exp (entry X j (σ,p.2)) :=
    scaled_pdf ht ha _ _
  rw [Heat.integral_post _ (Channel.continuous_signal _).measurable ht, Heat.density]
  simp only [he, mul_left_comm (f _) a, integral_const_mul]
  exact mul_div_mul_left _ _ hp

theorem mixture_eq (hν : IsFreeBoundaryState betaChi ν) (X : ℝ) (j : Tag) (p : Sample)
    {t : ℝ} (ht : 0 < t) (ha : t * Real.sqrt (j.2 / X) = 1) :
    Channel.blend ν j.1 t (p.1, t • p.2 j) =
      Real.log (density ν X (neighborhood {j.1}) (boundary j.1) {j} p) -
      Real.log (Budget.actual ν (boundary j.1) p.1) -
      Real.log (density ν X {j.1} ∅ {j} p) := by
  have he := with_neighbors hν X j p
  have hp := Budget.positive ν (boundary j.1) p.1
  have hq := density_pos ν X (neighborhood {j.1}) (boundary j.1) {j} p
  have hr := density_pos ν X {j.1} ∅ {j} p
  let b := ∫ τ, Real.exp (Channel.logRatio ν j.1 p.1 τ) *
      Real.exp (entry X j (τ,p.2)) ∂ν.toMeasure
  have hb : 0 < b := pos_of_mul_pos_right (hq.trans_eq he) hp.le
  change Real.log (∫ τ, Real.exp (Channel.logRatio ν j.1 p.1 τ)
    ∂Heat.post ν.toMeasure (Channel.signal j.1) t (t • p.2 j)) = _
  rw [post_integral ν X j p ht ha, ← single hν X j p, Real.log_div hb.ne' hr.ne', he,
    Real.log_mul hp.ne' hb.ne']
  ring

private theorem lift_integral {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure A} {Q : Measure B} {g : A → B} (hg : MeasurePreserving g P Q)
    {f : B → ℝ} (hf : Measurable f) :
    (∫ p, f (g p) ∂P) = ∫ x, f x ∂Q :=
  (integral_map hg.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (by rw [hg.map_eq])

theorem integral_blend (ν : Channel.State) (X : ℝ) (j : Tag) {t : ℝ}
    (ht : 0 < t) (ha : t * Real.sqrt (j.2 / X) = 1) :
    (∫ p, Channel.blend ν j.1 t (Channel.data j.1 t p) ∂Channel.joint ν) =
      ∫ p, Channel.blend ν j.1 t (p.1, t • p.2 j) ∂law ν X := by
  have hp : MeasurePreserving (fun p : Sample => (p.1,p.2 j)) (ν.toMeasure.prod noise)
      (Channel.joint ν) :=
    (MeasurePreserving.id _).prod
      (measurePreserving_eval_infinitePi (fun _ : Tag => Heat.noise (Fin 2)) j)
  have hm := Channel.measurable_blend ν j.1 ht
  have hs : Measurable (fun p : Channel.Space => Channel.blend ν j.1 t (Channel.data j.1 t p)) :=
    hm.comp (Channel.measurable_data j.1 t)
  have hn : Measurable (fun p : Sample => Channel.blend ν j.1 t (p.1,t • p.2 j)) :=
    hm.comp (measurable_fst.prodMk (((measurable_pi_apply j).comp measurable_snd).const_smul t))
  rw [← lift_integral hp hs, ← lift_integral (preserving ν X) hn]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    simp only [Channel.data, Heat.read, record, signal, smul_add, smul_smul, ha, one_smul]

private theorem formula (hν : IsFreeBoundaryState betaChi ν) (X : ℝ) (i : Site) (s : ℝ) :
    let j : Tag := (i,s^2)
    Channel.observedInfo (table hν X) i s =
      (∫ p, Real.log (density ν X (neighborhood {i}) (boundary i) {j} p) ∂law ν X) -
      (∫ p, Real.log (Budget.actual ν (boundary i) p.1) ∂law ν X) -
      ∫ p, Real.log (density ν X {i} ∅ {j} p) ∂law ν X := by
  intro j
  have h₁ : truth (boundary i) ∪ (flat {i} s).read = labels (boundary i) {j} := by
    simp [labels, Panel.read, flat, j]
  have h₂ : (flat {i} s).read = labels ∅ {j} := by
    simp [labels, Panel.read, flat, truth, j]
  have hw (U : Finset Site) : ResamplesWindow betaChi U ν :=
    resamplesWindow_of_gibbs (free_isGibbs hν) _
  have hu : boundary i ⊆ neighborhood {i} := sdiff_subset
  have hd : ∀ k ∈ ({j} : Finset Tag), k.1 ∈ neighborhood {i} := by
    intro k hk
    rw [mem_singleton.mp hk]
    exact subset_neighborhood _ (mem_singleton_self i)
  have he := (truth_density X hν (boundary i)).compute
  change cost same base _ _ =
    ∫ p, Real.log (Budget.actual ν (boundary i) p.1) ∂law ν X at he
  rw [← cost_eq X (hw _) hu hd, ← cost_eq X (hw _) (empty_subset _)
      (show ∀ k ∈ ({j} : Finset Tag), k.1 ∈ ({i} : Finset Site) by simp [j]),
    ← he, ← h₁, ← h₂]
  change H ν X (truth (boundary i)) + H ν X (flat {i} s).read -
    H ν X (truth (boundary i) ∪ (flat {i} s).read) = _
  unfold H
  rw [sum_union (truth_read _ _)]
  ring

theorem calibrated (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) :
    Channel.Calibrated (table hν (susceptibility ν r)) r := by
  intro i s hs
  let X := susceptibility ν r
  let t := Channel.deviation ν r s
  let j : Tag := (i,s^2)
  have hx : 0 < X := NonGaussian.Threshold.boxSum_pos hν r
  have hp : 0 < s := zero_lt_one.trans_le hs
  have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hx) hp
  have ha : t * Real.sqrt (j.2 / X) = 1 := by
    change Real.sqrt X / s * Real.sqrt (s ^ 2 / X) = _
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hp.le]
    have h := Real.sqrt_pos.mpr hx
    field_simp
  change Channel.observedInfo (table hν X) i s =
    ∫ p, Channel.blend ν j.1 t (Channel.data j.1 t p) ∂Channel.joint ν
  rw [integral_blend ν X j ht ha, formula hν X i s]
  have hi := log_integrable ν X (neighborhood {i}) (boundary i) {j}
  have hj := log_integrable ν X {i} ∅ {j}
  have hk : Integrable (fun p : Sample => Real.log (Budget.actual ν (boundary i) p.1))
      (law ν X) := (spin_law X ν).integrable_comp_of_integrable (Budget.log_integrable ν _)
  have hr : Integrable (fun p : Sample =>
      Real.log (density ν X (neighborhood {i}) (boundary i) {j} p) -
      Real.log (Budget.actual ν (boundary i) p.1)) (law ν X) := hi.sub hk
  rw [← integral_sub hi hk, ← integral_sub hr hj]
  exact integral_congr_ae (ae_of_all _ fun p => (mixture_eq hν X j p ht ha).symm)

theorem point_bound (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) {C : ℝ}
    (hc : 72 * |betaChi| ≤ C) : PointBound (table hν (susceptibility ν r)) r C :=
  (calibrated hν r).pointBound hν hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.White
end
