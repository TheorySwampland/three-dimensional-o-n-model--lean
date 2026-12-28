module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Posterior
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Calibration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A noisy spin and its exact neighbours in a finite resampled window.
The susceptibility used for the precision may come from a different law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian White
open LayerBridge.Surface (InRegion)
open LayerBridge.Exterior (read)
open StatisticalMechanics.FixedCenter.Five
open Stress.Fixed.Construction.Displacement.Report


variable {ν : Channel.State} {X : ℝ} {U : Finset Site} {i : Site}

private theorem evidence (hν : InRegion betaChi U ν)
    (X : ℝ) (j : Tag) (hu : neighborhood {j.1} ⊆ U) (p : Sample) :
    let E := fun τ : Channel.Field => Real.exp (entry X j (τ,p.2))
    White.density ν X {j.1} ∅ {j} p = (∫ τ, E τ ∂ν.toMeasure) ∧
    White.density ν X (neighborhood {j.1}) (boundary j.1) {j} p =
      Budget.actual ν (boundary j.1) p.1 * ∫ τ, Real.exp (Channel.logRatio ν j.1 p.1 τ) *
        E τ ∂ν.toMeasure := by
  intro E
  let F := fun τ : Channel.Field => Real.exp (Channel.logRatio ν j.1 p.1 τ) * E τ
  have hm : Measurable E :=
    (((measurable_entry X j).comp (measurable_id.prodMk measurable_const)).exp)
  have hf : Measurable F :=
    (Channel.continuous_ratio_right ν j.1 p.1).measurable.exp.mul hm
  have hE (τ ζ : Channel.Field) (ht : τ j.1 = ζ j.1) : E τ = E ζ :=
    congrArg Real.exp (entry_on (X := X) (j := j) (x := (τ,p.2)) (y := (ζ,p.2)) ht rfl)
  have hF (τ ζ : Channel.Field) (ht : τ j.1 = ζ j.1) : F τ = F ζ := by
    have he : read {j.1} τ = read {j.1} ζ := by
      funext i
      change τ i.val = ζ i.val
      rw [mem_singleton.mp i.property, ht]
    unfold F Channel.logRatio Channel.localLog Channel.marginalLog
    rw [he, hE τ ζ ht]

  have lift {G : Channel.Field → ℝ} (hg : Measurable G)
      (hz : ∀ τ ζ, τ j.1 = ζ j.1 → G τ = G ζ) :
      (∫ τ, G τ ∂ν.toMeasure) = ∫ η, G (fillRegion {j.1} p.1 η) *
        windowDensity 2 {j.1} (betaChi,ν) η ∂reference 2 {j.1} := by
    have hw := (hν _ ((subset_neighborhood _).trans hu)).window
    refine Eq.trans ?_ (integral_window hw (hg.comp (continuous_fill {j.1} p.1).measurable))
    exact integral_congr_ae (ae_of_all _ fun τ => hz τ _ (by simp [fillRegion]))
  constructor
  · rw [lift hm hE, White.density, sdiff_empty]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    simp only [White.weight, sum_singleton, Budget.actual, fill, Layer.fill_read, E]
    exact mul_comm _ _
  change _ = _ * ∫ τ, F τ ∂ν.toMeasure
  have hB : boundary j.1 ⊆ neighborhood {j.1} := sdiff_subset
  have hh : neighborhood (neighborhood {j.1} \ boundary j.1) ⊆ neighborhood {j.1} := by
    rw [White.complement]
  rw [lift hf hF, White.density, White.complement, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  have he : read (boundary j.1) (fillRegion {j.1} p.1 η) = read (boundary j.1) p.1 := by
    funext x
    have hx := (mem_sdiff.mp x.property).2
    simp only [LayerBridge.Exterior.read, fillRegion, dite_eq_right hx]
  simp only [White.weight, sum_singleton, fill, factor hν hu hB hh,
    White.complement, Layer.density_fill]
  simp only [Budget.actual, he, F, E, Channel.logRatio,
    Channel.localLog, Channel.marginalLog, Layer.fill_read, Real.exp_sub,
    Real.exp_log (conditionalDensity_pos _ _ _ _), Real.exp_log (windowDensity_pos _ _ _)]
  have hw := (windowDensity_pos betaChi ν η).ne'
  field_simp


private theorem ratio (hν : InRegion betaChi U ν) (X : ℝ) (j : Tag)
    (hu : neighborhood {j.1} ⊆ U) (p : Sample) {t : ℝ}
    (ht : 0 < t) (ha : t * Real.sqrt (j.2 / X) = 1) :
    Channel.blend ν j.1 t (p.1, t • p.2 j) =
      Real.log (White.density ν X (neighborhood {j.1}) (boundary j.1) {j} p) -
      Real.log (Budget.actual ν (boundary j.1) p.1) -
      Real.log (White.density ν X {j.1} ∅ {j} p) := by
  obtain ⟨hs, he⟩ := evidence hν X j hu p
  have hp := Budget.positive ν (boundary j.1) p.1
  have hq := White.density_pos ν X (neighborhood {j.1}) (boundary j.1) {j} p
  have hr := White.density_pos ν X {j.1} ∅ {j} p
  let b := ∫ τ, Real.exp (Channel.logRatio ν j.1 p.1 τ) *
      Real.exp (entry X j (τ,p.2)) ∂ν.toMeasure
  have hb : 0 < b := pos_of_mul_pos_right (hq.trans_eq he) hp.le
  change Real.log (∫ τ, Real.exp (Channel.logRatio ν j.1 p.1 τ)
    ∂Heat.post ν.toMeasure (Channel.signal j.1) t (t • p.2 j)) = _
  rw [White.post_integral ν X j p ht ha, ← hs, Real.log_div hb.ne' hr.ne', he,
    Real.log_mul hp.ne' hb.ne']
  ring


def point (ν : Channel.State) (X : ℝ) (U : Finset Site) (i : Site) (s : ℝ) : ℝ :=
  cmi (H ν X U) (truth {i}) (flat {i} s).read (truth (boundary i))

private theorem formula (hν : InRegion betaChi U ν) (X : ℝ) (hu : neighborhood {i} ⊆ U)
    (s : ℝ) :
    let j : Tag := (i,s^2)
    point ν X U i s = (∫ σ, Channel.logRatio ν i σ σ ∂ν.toMeasure) -
      ((∫ p, Real.log (White.density ν X (neighborhood {i}) (boundary i) {j} p) ∂White.law ν X) -
      (∫ p, Real.log (Budget.actual ν (boundary i) p.1) ∂White.law ν X) -
      ∫ p, Real.log (White.density ν X {i} ∅ {j} p) ∂White.law ν X) := by
  intro j
  have hs : {i} ⊆ U := (subset_neighborhood _).trans hu
  have hb : boundary i ⊆ neighborhood {i} := sdiff_subset
  have hw := (hν U (Subset.refl _)).window
  have he : boundary i ∪ {i} = neighborhood {i} := by
    rw [boundary, union_comm, union_sdiff_of_subset (subset_neighborhood _)]
  have hh := entropy hν hu hb (show neighborhood (neighborhood {i} \ boundary i) ⊆
      neighborhood {i} by rw [White.complement])
  rw [White.complement] at hh
  have hp : ∀ x ∈ sites (flat {i} s).read, Sum.inl x ∈ truth {i} := by
    rw [sites_read]
    exact fun x hx => (mem_truth _ _).mpr hx
  have hn := generate hw X (B := truth (boundary i) ∪ truth {i})
    (E := (flat {i} s).read) (fun x hx => mem_union_right _ (hp x hx))

  have h₁ : truth (boundary i) ∪ (flat {i} s).read = labels (boundary i) {j} := by
    simp [labels, Panel.read, flat, j]
  have h₂ : (flat {i} s).read = labels ∅ {j} := by
    simp [labels, Panel.read, flat, truth, j]
  have hd : ∀ k ∈ ({j} : Finset Tag), k.1 ∈ neighborhood {i} := by
    intro k hk
    rw [mem_singleton.mp hk]
    exact subset_neighborhood _ (mem_singleton_self i)
  have hh' : sites (flat {i} s).read ⊆ U := by
    rw [sites_read]
    exact hs
  have hg : sites (truth (boundary i) ∪ (flat {i} s).read) ⊆ U := by
    rw [sites_union, sites_truth]
    exact union_subset (hb.trans hu) hh'
  rw [point, cmi, Channel.diagonal, generate hw X hp, union_comm (flat {i} s).read,
    show truth {i} ∪ (flat {i} s).read ∪ truth (boundary i) =
      truth (boundary i) ∪ truth {i} ∪ (flat {i} s).read by ac_rfl, hn, ← truth_union, he,
    spin_entropy hν X hs, spin_entropy hν X hu, hh,
    H_of_subset ν X hh', H_of_subset ν X hg,
    ← cost_eq X (hν _ hu).window hb hd, ← cost_eq X (hν _ hs).window (empty_subset _)
      (show ∀ k ∈ ({j} : Finset Tag), k.1 ∈ ({i} : Finset Site) by simp [j]),
    ← h₁, ← h₂,
    spin_integral X ν (Budget.continuous_actual ν (boundary i)).measurable.log]
  have hz : ∑ k ∈ truth (boundary i), charge ν X k = 0 := by
    apply sum_eq_zero
    intro k hk
    obtain ⟨j, _, rfl⟩ := mem_image.mp hk
    rfl
  unfold White.H Layer.marginalEntropy Budget.actual
  rw [sum_union (truth_read _ _), hz]
  ring


/-- The precision uses X from the ambient state. No hypothesis on the
distribution outside the resampling window enters this estimate. -/
theorem point_bound (hν : InRegion betaChi U ν) (hx : 0 < X)
    (hu : neighborhood {i} ⊆ U) {s : ℝ} (hs : 0 < s) {C : ℝ} (hc : 72 * |betaChi| ≤ C) :
    point ν X U i s ≤ C * Real.sqrt X / s := by
  let t := Real.sqrt X / s
  let j : Tag := (i,s^2)
  have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hx) hs
  have ha : t * Real.sqrt (j.2 / X) = 1 := by
    change Real.sqrt X / s * Real.sqrt (s ^ 2 / X) = _
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hs.le]
    have h := Real.sqrt_pos.mpr hx
    field_simp
  have hi := White.log_integrable ν X (neighborhood {i}) (boundary i) {j}
  have hj := White.log_integrable ν X {i} ∅ {j}
  have hk : Integrable (fun p : Sample => Real.log (Budget.actual ν (boundary i) p.1))
      (White.law ν X) := (spin_law X ν).integrable_comp_of_integrable (Budget.log_integrable ν _)
  have hr : Integrable (fun p : Sample =>
      Real.log (White.density ν X (neighborhood {i}) (boundary i) {j} p) -
      Real.log (Budget.actual ν (boundary i) p.1)) (White.law ν X) := hi.sub hk
  have hb := Channel.loss ν j.1 ht
  rw [integral_blend ν X j ht ha] at hb
  rw [formula hν X hu, ← integral_sub hi hk, ← integral_sub hr hj, mul_div_assoc]
  have he := integral_congr_ae (μ := White.law ν X)
    (ae_of_all _ fun p => (ratio hν X j hu p ht ha).symm)
  rw [he]
  exact hb.trans (mul_le_mul_of_nonneg_right hc ht.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
end
