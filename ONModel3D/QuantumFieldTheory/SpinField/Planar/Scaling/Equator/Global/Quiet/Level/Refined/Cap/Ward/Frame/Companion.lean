module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Arc

/-! Couple two exterior curves related by a small spatial displacement.
The same displacement relates the vertical germs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}
open QFTInfra.CFT (axis)
variable {i : Fin 3} {u : Point 2}
variable {σ b : ℝ} {R : Spacing}
open Cayley (transform Far)
open Evolution (Source)
open scoped Classical Matrix
open Pose (near)
variable {d : Scalar.Law Q c Δ} {W : Test Q c → ℂ} {w : ℂ} {D : ℝ}

theorem across (d : Scalar.Law Q c Δ) (R : Spacing) (f : Source Q c)
    (hi : i ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∃ g : Source Q c,
      Maps Δ f.val g.val (normalized i 1 R.val t) := by
  filter_upwards [short,shift_far d hi R f] with t ht hf
  exact ⟨⟨_,hf⟩,shift_maps d hi R f.val ht⟩

theorem companion {f g : Source Q c} (hi : i ≠ 0) (ht : Short t)
    (h : Maps Δ f.val g.val (normalized i 1 R.val t)) :
    ∀ᶠ θ in 𝓝 (0:ℝ),
      Maps Δ (path d R f θ).val (path d R g θ).val (normalized i 1 R.val t) := by
  filter_upwards [small_angle,path_maps d R f,path_maps d R g] with θ hθ hf hg
  have he := (h.then_move hg).replace
    (B := normalized i 1 R.val t ∘ normalized 0 (-1) R.val (half θ))
    (fun z => (normalized_commute R.property hi ht hθ z).symm)
  constructor
  · intro z w hz
    obtain ⟨y,hy,rfl⟩ := hf.onto z w hz
    exact he.forward _ _ hy
  intro z w hz
  obtain ⟨y,hy,rfl⟩ := he.onto z w hz
  exact ⟨_,hf.forward y w hy,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
