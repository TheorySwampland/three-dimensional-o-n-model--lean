module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Continuity
import UniqueCFT.Limit.Transport

/-! A bounded observation may depend continuously on a parameter following the mesh. Use a single joint weak limit before substituting the lattice field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Letter.Packet.Field
open Recovery.Strong
open Critical.Interaction (radius)
open scoped Classical Topology

local notation "Φ" => Field 2
local notation "Ω" => SpinConfiguration 2

variable {μ Q : FieldLaw 2} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {Δ : ℝ}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    {U : Set (Point 2)} {X Y : Field 2 → ℝ}

open scoped BoundedContinuousFunction

def sample (S : LatticeFamily) (z : Spacing → Spacing) (b : Spacing) (σ : Ω) :=
  (z b).val • S b σ

theorem moving {E : Type} [TopologicalSpace E] (hS : IsRawField S)
    (hl : Tendsto (fun k => law ν S z (a k)) atTop (𝓝 μ))
    {u : ℕ → E} {r : E} (hu : Tendsto u atTop (𝓝 r)) {F : Φ → E → ℝ}
    (hf : Continuous (Function.uncurry F)) (hb : ∀ ω x, F ω x ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun k => ∫ σ, F (sample S z (a k) σ) (u k) ∂ν.toMeasure) atTop
      (𝓝 (∫ ω, F ω r ∂μ.toMeasure)) := by
  let G : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun x => min 1 (max 0 x))
    (continuous_const.min (continuous_const.max continuous_id)) 1 fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
      exact min_le_left _ _
  have he (ω : Φ) (x : E) : G (F ω x) = F ω x := by
    change min 1 (max 0 (F ω x)) = _
    rw [max_eq_right (hb ω x).1,min_eq_right (hb ω x).2]
  have hc (x : E) : Continuous (fun ω => F ω x) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have hm := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (UniqueCFT.tendsto_map_joint (T := F) hl hu hf) G
  have hi (P : FieldLaw 2) (x : E) :
      (∫ s, G s ∂(P.map fun ω => F ω x).toMeasure) = ∫ ω, F ω x ∂P.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map (hc x).aemeasurable
      G.continuous.aestronglyMeasurable]
    simp only [he]
  simp only [hi] at hm
  refine hm.congr fun k => ?_
  rw [law,ProbabilityMeasure.toMeasure_map,integral_map
    (lattice_scaled hS z (a k)).1.aemeasurable (hc _).aestronglyMeasurable]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
