module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Action
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Pull
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! Joint movement of temperature-window limits and logarithmic
dilation times. For times approaching zero from below the spatial
dilation approaches one from above. For arbitrary times, compactness
permits comparison through a common nonpositive translation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Infrared (zoom spatial)
open Equator.Orbit (pullLaw tendsto_pullLaw_above)

variable {S : LatticeFamily} {P : FieldLaw 2} {Y : ℕ → FieldLaw 2}
  {t : ℕ → ℝ} {η c C : ℝ}

theorem Growth.action_mem (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hS : IsRawField S) (hP : P ∈ family S) (r : ℝ) : action r P ∈ family S :=
  hg.zoom_mem hη hc hC hS hP (Real.exp_pos r)

private theorem zoom_congr {G F : ℝ → ℝ} {s : ℝ} (he : G s = F s) :
    zoom P G s = zoom P F s := by simp only [zoom, he]

theorem Growth.action_add (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hS : IsRawField S) (hP : P ∈ family S) (r s : ℝ) :
    action (r+s) P = action r (action s P) := by
  obtain ⟨_, _, _, h⟩ := hP
  have hp := (h.strict hS hg hη hc hC).positive _ (Real.exp_pos s)
  unfold action flow
  rw [Real.exp_add, ← Infrared.zoom_zoom P (Real.exp_pos s) (Real.exp_pos r) hp]
  exact zoom_congr (h.profile_zoom hS hg hη hc (Real.exp_pos s) hp (Real.exp_pos r)).symm

private theorem action_pull (P : FieldLaw 2) (s : ℝ) :
    action s P = (pullLaw ⟨(Real.exp s)⁻¹, inv_pos.mpr (Real.exp_pos s)⟩ P).map
      (fun ω => ((Real.sqrt (profile P (Real.exp s)))⁻¹ * (Real.exp s ^ 3)⁻¹) • ω) := by
  let r : Spacing := ⟨(Real.exp s)⁻¹, inv_pos.mpr (Real.exp_pos s)⟩
  have hc : Continuous (fun ω : Field 2 => ω.comp (Dilation.pull r)) :=
    ((Dilation.pull r).precomp ℝ).continuous
  rw [action, flow, Infrared.zoom_map]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [pullLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_const_smul _).measurable hc.measurable]
  refine congrArg (fun f => P.toMeasure.map f) ?_
  funext ω
  apply ContinuousLinearMap.ext
  intro g
  simp only [Function.comp_apply, spatial, dite_eq_left (Real.exp_pos s), smul_apply,
    ContinuousLinearMap.comp_apply, map_smul, mul_smul, r]

theorem Growth.from_below (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hS : IsRawField S) (hY : ∀ i, Y i ∈ family S) (hl : Tendsto Y atTop (𝓝 P))
    (ht : Tendsto t atTop (𝓝 0)) (ht' : ∀ i, t i ≤ 0) :
    Tendsto (fun i => action (t i) (Y i)) atTop (𝓝 P) := by
  obtain ⟨_, _, _, h⟩ := hg.closed_limit hη hc hS hY hl
  have he : Tendsto (fun i => Real.exp (t i)) atTop (𝓝 1) := by
    simpa only [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp ht
  have hp := hg.moving_profile hη hc hS hY hl zero_lt_one (fun i => Real.exp_pos (t i)) he
  rw [h.profile_one hS hg hη hc] at hp
  let r (i : ℕ) : Spacing := ⟨(Real.exp (t i))⁻¹, inv_pos.mpr (Real.exp_pos _)⟩
  have hr (i : ℕ) : 1 ≤ (r i).val :=
    (one_le_inv₀ (Real.exp_pos _)).mpr (Real.exp_le_one_iff.mpr (ht' i))
  have hr' : Tendsto (fun i => (r i).val) atTop (𝓝 1) := by
    simpa only [inv_one] using he.inv₀ one_ne_zero
  have ha := hp.sqrt
  rw [Real.sqrt_one] at ha
  have hw := tendsto_map_smul (tendsto_pullLaw_above hl hr hr')
    ((ha.inv₀ one_ne_zero).mul ((he.pow 3).inv₀ (by norm_num)))
  have hid : P.map (fun ω => ω) = P := ProbabilityMeasure.toMeasure_injective Measure.map_id
  simp only [inv_one, one_pow, one_mul, one_smul, hid] at hw
  simp_rw [action_pull]
  exact hw

theorem Growth.action_zero (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hS : IsRawField S) (hP : P ∈ family S) : action 0 P = P := by
  have := OrderedPhase.fieldLaw_t2Space 2
  exact tendsto_nhds_unique tendsto_const_nhds (hg.from_below hη hc hS
    (Y := fun _ => P) (fun _ => hP) tendsto_const_nhds
    (t := fun _ => 0) tendsto_const_nhds (fun _ => le_rfl))

theorem Growth.moving_zero (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hS : IsRawField S) (hY : ∀ i, Y i ∈ family S) (hl : Tendsto Y atTop (𝓝 P))
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun i => action (t i) (Y i)) atTop (𝓝 P) := by
  have := OrderedPhase.fieldLaw_t2Space 2
  let u (i) := min (t i) 0
  let v (i) := u i - t i
  have hu : Tendsto u atTop (𝓝 0) := by simpa only [min_self] using ht.min (tendsto_const_nhds (x := (0:ℝ)))
  have hv : Tendsto v atTop (𝓝 0) := by simpa only [sub_self] using hu.sub ht
  let W i := action (t i) (Y i)
  have hw (i) : W i ∈ family S := hg.action_mem hη hc hC hS (hY i) (t i)
  have h₁ := hg.from_below hη hc hS hY hl hu (fun _ => min_le_right _ _)
  refine tendsto_of_subseq_tendsto fun a ha => ?_
  obtain ⟨Q, _, k, hk, hQ⟩ := hg.compact_limit hη hc hS (Y := W ∘ a) (fun _ => hw _)
  have h₀ := ha.comp hk.tendsto_atTop
  have h₂ := hg.from_below hη hc hS (Y := W ∘ a ∘ k) (fun _ => hw _)
    hQ.1 (hv.comp h₀) (fun _ => sub_nonpos.mpr (min_le_left _ _))
  have he : Q = P := by
    refine tendsto_nhds_unique_of_eventuallyEq h₂ (h₁.comp h₀) (Eventually.of_forall fun i => ?_)
    simp only [Function.comp_apply, W, v, ← hg.action_add hη hc hC hS (hY _), sub_add_cancel]
  subst Q
  exact ⟨k, hQ.1⟩

theorem Growth.moving_action (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hS : IsRawField S) (hY : ∀ i, Y i ∈ family S) (hl : Tendsto Y atTop (𝓝 P))
    {s : ℝ} (ht : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun i => action (t i) (Y i)) atTop (𝓝 (action s P)) := by
  have hs := Real.exp_pos s
  have hp := (hg.orbit hη hc hC hS (hg.closed_limit hη hc hS hY hl)).strict.positive _ hs
  have hr := hg.moving_profile hη hc hS hY hl hs (fun _ => hs) tendsto_const_nhds
  have hsp : Continuous (fun ω : Field 2 => ω.comp (spatial (Real.exp s))) :=
    ((spatial (Real.exp s)).precomp ℝ).continuous
  have hw := tendsto_map_smul (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl hsp)
    (hr.sqrt.inv₀ (Real.sqrt_pos.mpr hp).ne')
  have hv := ht.sub_const s
  rw [sub_self] at hv
  refine (hg.moving_zero hη hc hC hS (Y := action s ∘ Y)
    (fun i => hg.action_mem hη hc hC hS (hY i) s) hw hv).congr fun i => ?_
  rw [Function.comp_apply, ← hg.action_add hη hc hC hS (hY i), sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
