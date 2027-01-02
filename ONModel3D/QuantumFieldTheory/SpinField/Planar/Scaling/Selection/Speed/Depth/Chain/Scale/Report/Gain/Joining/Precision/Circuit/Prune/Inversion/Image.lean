module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Inversion.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Residual

/-! Invert a bounded magnetic cylinder and keep its support and its range, also off the original probability support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Inversion

open Critical MeasureTheory Filter
open QFTInfra.Foundation (Point)
open QFTInfra.CFT (inversion)
open Equator.Rigid (normalizedLaw)
open Letter.Packet.Field
open Letter.Packet.Field.Plane.Vertex (Punctured offPole invertObservation invert_cylinder kelvin_test_support kelvin_joint_law)
open Recovery.Strong.Magnetic (record info info_le info_mono evaluate)
open Recovery.Strong.Exterior (Cylinder)
open Recovery.Layer.Match.Sphere (unit)
open Transformation.Vector (lift lift_inversion)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)
open scoped RealInnerProductSpace Classical

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)
    {X Y X' Y' : Field 2 → ℝ}

local notation "ρ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

open Finset
open Recovery.Strong
open Recovery.Relay.Label (clip clip_nonneg clip_le_one clip_eq)
open scoped BoundedContinuousFunction

variable {U V : Set (Point 2)}

theorem table_cylinder {I : Type} [Fintype I] (f : I → SpinTest 2)
    (hc : ∀ i, HasCompactSupport ⇑(f i)) (hv : ∀ i, tsupport ⇑(f i) ⊆ V)
    (g : (I → ℝ) → ℝ) (hg : Continuous g) (h₀ : ∀ y, g y ∈ Set.Icc (0:ℝ) 1) :
    Cylinder V (fun ω => g fun i => ω (f i)) := by
  let p : I → Magnetic.Window V := fun i => ⟨f i,hc i,hv i⟩
  let S := univ.image p
  let e : I → ↥S := fun i => ⟨p i,mem_image_of_mem _ (mem_univ _)⟩
  let F := fun u : ↥S → ℝ => g (u ∘ e)
  have hF : Continuous F := hg.comp (continuous_pi fun i => continuous_apply (e i))
  have hB (u : ↥S → ℝ) : ‖F u‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (h₀ _).1]
    exact (h₀ _).2
  exact ⟨S,BoundedContinuousFunction.ofNormedAddCommGroup F hF 1 hB,rfl⟩

theorem cylinder_kelvin (Δ : ℝ) (hX : Cylinder U X)
    (hx : ∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) (hU : U ⊆ offPole) (hv : inversion '' U ⊆ V) :
    ∃ Y, Doubles Δ X Y ∧ Cylinder V Y ∧ ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨S,P,hP⟩ := hX
  let f (i : ↥S) := i.val.val
  have hc (i : ↥S) : HasCompactSupport ⇑(f i) := i.val.property.1
  have hf (i : ↥S) : 0 ∉ tsupport ⇑(f i) :=
    fun h => hU (i.val.property.2 h) rfl
  let g := clip ∘ P
  have hg : Continuous g := continuous_const.max (continuous_const.min P.continuous)
  have hb (y : ↥S → ℝ) : g y ∈ Set.Icc (0:ℝ) 1 := ⟨clip_nonneg _,clip_le_one _⟩
  have he : X = fun ω => g (fun i => ω (f i)) := by
    funext ω
    have h := hx ω
    rw [hP] at h ⊢
    exact (clip_eq h.1 h.2).symm
  rw [he]
  refine ⟨_,Doubles.of_finite f hc hf g hg.measurable,?_,fun _ => hb _⟩
  exact table_cylinder (fun i => lift (kelvin Δ) (f i))
    (fun i => (lift_inversion (kelvin_acts Δ) (hc i) (hf i)).1)
    (fun i => (kelvin_test_support (Δ := Δ) (hc i) (hf i)).trans
      ((Set.image_mono i.val.property.2).trans hv)) g hg hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Inversion
end
