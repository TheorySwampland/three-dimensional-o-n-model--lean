module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Pose.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Hilbert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Physical

/-! Physical compression of the left products and a localized right action
give the thermal product tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge

open Filter MeasureTheory UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra (resolvent)
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Contact.Outer
open scoped InnerProductSpace

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}

theorem local_products (β : ℕ → Length.Band)
    (hV : (V : Filter Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop) {p q : Light.Patch} {D E : Set ℂ}
    (hP : Light.Plane.At V t D p) (hQ : Light.Plane.At V t E q)
    (hgrid : ∀ᶠ j : Index in V, p j.1 j.2.1 ∪ q j.1 j.2.1 ⊆ Equator.Plane.layer j.2.1)
    (h₁ : ∀ X Y, Wave.On V p X → Wave.On V q Y →
      Multiply.Local (Surface.Plane.realize β hV ht) (Surface.Plane.localNet β hV ht D)
        (Ultra.operator V Y) (Ultra.operator V X))
    (h₂ : ∀ Y, Wave.On V q Y → Surface.Plane.observe β hV ht Y ∈ Surface.Plane.localNet β hV ht E) :
    Products V (Surface.Patch.joint β p q) (resolvent (Surface.Plane.origin β hV ht)
      (Surface.Plane.localNet β hV ht D) (Surface.Plane.localNet β hV ht E)) := by
  let Z : Ultra.operators Wave.Layer := ⟨fun _ => 0,⟨0,fun _ => by simp⟩⟩
  have hZ : Wave.On V q Z := by
    unfold Wave.On
    filter_upwards [hgrid] with j hj
    have hq : q.bits j ⊆ Light.Patch.total j := Equator.Plane.block_mono le_rfl (Finset.subset_union_right.trans hj)
    have hzero : Matrix.of (fun _ _ : UniqueCFT.Entropy.Pattern (Light.Patch.total j) => (0 : ℂ)) = 0 :=
      Matrix.of_zero
    exact ⟨hq,0,by simp [Z,Wave.onRegion,hzero]⟩
  let Ω := Surface.Plane.origin β hV ht
  let v := Surface.Plane.realize β hV ht
  let w := Surface.Plane.inject β hV ht
  refine vacuum β p q hgrid w (Surface.Plane.realize_origin β hV ht).symm ?_ ?_ ?_
  · intro X hX
    change Surface.Plane.observe β hV ht X ∈ Surface.Plane.localNet β hV ht D
    rw [← Surface.Plane.realize_observe]
    exact (h₁ X Z hX hZ).mem
  · intro Y hY
    exact ⟨Surface.Plane.observe β hV ht Y,h₂ Y hY,
      Surface.Plane.inject_observe β hV ht hQ.framed hY⟩
  · intro X Y hX hY x
    calc
      _ = ⟪x,Recover.pullback v (Ultra.operator V X * Ultra.operator V Y) Ω⟫_ℂ :=
        (Recover.pullback_inner v _ _ _).symm
      _ = ⟪x,Surface.Plane.observe β hV ht X (Surface.Plane.observe β hV ht Y Ω)⟫_ℂ := by
        have he := (h₁ X Y hX hY).product
        change Recover.pullback v (Ultra.operator V X * Ultra.operator V Y) =
          Recover.pullback v (Ultra.operator V X) * Recover.pullback v (Ultra.operator V Y) at he
        rw [he]
        change ⟪x,Recover.pullback v (Ultra.operator V X)
          (Recover.pullback v (Ultra.operator V Y) Ω)⟫_ℂ = _
        simp only [v,Surface.Plane.realize_observe]
      _ = _ := by
        dsimp only [w]
        rw [Surface.Plane.inject_observe β hV ht hQ.framed hY,
          Surface.Plane.inject_observe β hV ht hP.framed hX,LinearIsometry.inner_map_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge
end
