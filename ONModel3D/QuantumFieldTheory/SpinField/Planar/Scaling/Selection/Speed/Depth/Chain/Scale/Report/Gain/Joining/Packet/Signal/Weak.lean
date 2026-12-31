module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Probe
import Mathlib.Tactic.NormNum

/-! Transfer a strict calibration bound by weak convergence. Only the minimum cost sees the varying law and the compact scalar parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Normalize (Slot)
open Response.Block (Ready signal)
open scoped Classical Topology BoundedContinuousFunction

namespace Signal

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {n m : ℕ} {t D V τ z b b₀ b₁ H : ℝ} {μ : FieldLaw 2}
    {ψ : RealTest} {f : I → RealTest} {g : J → RealTest} {U : Reader (A × Tag.Bits)}


local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {X : Field 2 → Slot I J → ℝ} {l : Filter ℕ}
    {S : ℕ → Ω → Field 2}

def Available (ν : ProbabilityMeasure Ω) (X : Ω → Slot I J → ℝ)
    (D t V τ b₀ b₁ : ℝ) :=
  ∃ b ∈ Set.Icc b₀ b₁, ∃ Z, Tests ν (fun σ => b⁻¹ • X σ) Z D t V τ

set_option maxHeartbeats 1000000 in
theorem weak [l.NeBot] (hD : 0 < D) (ht : 0 < t) (hV : 0 < V) (hτ : 0 < τ)
    (hb₀ : 0 < b₀) (hx : Continuous X) (hh : ∀ ω, ‖X ω‖ ≤ H)
    (hs : ∀ i, Continuous (S i))
    (hw : Tendsto (fun i => ν.map (S i)) l (𝓝 μ))
    (ha : ∀ᶠ i in l, Available ν (X ∘ S i) D t V τ b₀ b₁) :
    ∃ b ∈ Set.Icc b₀ b₁, ∃ M : (Slot I J → ℝ) → Slot I J → ℝ, Measurable M ∧
      let p := fun ω => penalty D t V τ (b⁻¹ • X ω) (M (b⁻¹ • X ω))
      ∀ᶠ P : FieldLaw 2 in 𝓝 μ, Integrable p P.toMeasure ∧ (∫ ω, p ω ∂P.toMeasure) ≤ 1 := by
  obtain ⟨M,hm,hc,he⟩ := select I J hD t hV hτ (b₀⁻¹*H)
  let u (b : ℝ) := (max b₀ b)⁻¹
  have hu : Continuous u := (continuous_const.max continuous_id).inv₀
    (fun _ => (lt_max_of_lt_left hb₀).ne')
  have hf (ω b) : ‖u b • X ω‖ ≤ b₀⁻¹*H := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (lt_max_of_lt_left hb₀).le)]
    exact mul_le_mul (inv_anti₀ hb₀ (le_max_left _ _)) (hh _) (norm_nonneg _)
      (inv_nonneg.mpr hb₀.le)
  let p := fun (ω : Field 2) (b : ℝ) => penalty D t V τ (u b • X ω) (M (u b • X ω))
  have hp : Continuous (Function.uncurry p) :=
    hc.comp ((hu.comp continuous_snd).smul (hx.comp continuous_fst))
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Slot I J → ℝ) (b₀⁻¹*H)).exists_bound_of_continuousOn
    hc.continuousOn
  have hp' (ω b) : ‖p ω b‖ ≤ B :=
    hB _ (Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le (hf ω b)))
  have hk : ∀ᶠ i in l, ∃ b ∈ Set.Icc b₀ b₁,
      (∫ ω, p ω b ∂(ν.map (S i)).toMeasure) ≤ 3/4 := by
    filter_upwards [ha] with i hi
    obtain ⟨b,hb,Z,hz⟩ := hi
    refine ⟨b,hb,?_⟩
    have ht' : Continuous (fun ω => p ω b) := hc.comp (hx.const_smul (u b))
    rw [ProbabilityMeasure.toMeasure_map,integral_map (hs i).measurable.aemeasurable
      ht'.aestronglyMeasurable]
    have hu' : u b = b⁻¹ := by unfold u; rw [max_eq_right hb.1]
    have hh' (σ) : ‖b⁻¹ • (X ∘ S i) σ‖ ≤ b₀⁻¹*H := hu' ▸ hf (S i σ) b
    simpa only [p,hu',Function.comp_apply] using
      small hz hD ht hV hτ ((hx.comp (hs i)).const_smul b⁻¹) hh' hc he
  have hk₀ (i) : ∃ b, (∃ c ∈ Set.Icc b₀ b₁,
      (∫ ω, p ω c ∂(ν.map (S i)).toMeasure) ≤ 3/4) →
      b ∈ Set.Icc b₀ b₁ ∧ (∫ ω, p ω b ∂(ν.map (S i)).toMeasure) ≤ 3/4 := by
    by_cases h : ∃ c ∈ Set.Icc b₀ b₁, (∫ ω, p ω c ∂(ν.map (S i)).toMeasure) ≤ 3/4
    · obtain ⟨b,hb⟩ := h
      exact ⟨b,fun _ => hb⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose a ha₀ using hk₀
  have ha' := hk.mono ha₀
  have ha'' : ∀ᶠ i in l, a i ∈ Set.Icc b₀ b₁ := ha'.mono fun _ h => h.1
  obtain ⟨b,hb,hb'⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently ha''.frequently
  let L := comap a (𝓝 b) ⊓ l
  have : L.NeBot := neBot_inf_comap_iff_map'.mpr hb'
  have hl : L ≤ l := inf_le_right
  have hu' : Tendsto a L (𝓝 b) := tendsto_comap.mono_left inf_le_left
  have hi := Packet.Restart.joint_integral (hw.mono_left hl) hu' hp hp'
  have hj := le_of_tendsto hi ((ha'.mono fun _ h => h.2).filter_mono hl)
  have ht' : Continuous (fun ω => p ω b) := hc.comp (hx.const_smul (u b))
  let F : Field 2 →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup _
    ht' B (fun ω => hp' ω b)
  have hk' := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (show Tendsto id (𝓝 μ) (𝓝 μ) from tendsto_id) F
  refine ⟨b,hb,M,hm,?_⟩
  have he' : u b = b⁻¹ := by unfold u; rw [max_eq_right hb.1]
  filter_upwards [hk'.eventually_le_const
    (show (∫ ω, F ω ∂μ.toMeasure) < 1 from hj.trans_lt (by norm_num))] with P hP
  have hi' : Integrable (fun ω => p ω b) P.toMeasure :=
    (integrable_const B).mono' ht'.aestronglyMeasurable (.of_forall fun ω => hp' ω b)
  change (∫ ω, p ω b ∂P.toMeasure) ≤ 1 at hP
  simpa only [p,he'] using And.intro hi' hP

end Signal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
