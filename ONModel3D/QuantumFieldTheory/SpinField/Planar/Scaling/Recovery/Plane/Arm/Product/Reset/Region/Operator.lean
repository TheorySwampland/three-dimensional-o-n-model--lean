module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Assembly.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading.Action
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Adjoint

/-! A controlled reset is self-adjoint and commutes with readings outside the hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open Critical Filter Matrix UniqueCFT.Entropy
open Hole (Reading)
open Scaling.Equator.Loop.Time.Light
open Recovery.Plane.Contact (planePosition)
open scoped Matrix.Norms.L2Operator

variable (a : ℕ → Spacing) (X Z : Set ℂ) (hd : Disjoint X Z)

def reset : Ultra.operators Wave.Layer :=
  ⟨fun p => Hole.Project.T (Patch.total p) (Law.bits a X p)
      (Hole.Assembly.single (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits_le a Z p)),
    1, fun p => Hole.Project.T_norm_le_one (Hole.Assembly.single_normal (Hole.Layer.law p)
      (Law.bits_le a X p) (Law.bits_le a Z p) (Law.bits_disjoint a X Z p hd))⟩

theorem reset_norm (p : Index) : ‖(reset a X Z hd).val p‖ ≤ 1 :=
  Hole.Project.T_norm_le_one (Hole.Assembly.single_normal (Hole.Layer.law p)
    (Law.bits_le a X p) (Law.bits_le a Z p) (Law.bits_disjoint a X Z p hd))

theorem reset_self (V : Ultrafilter Index) :
    IsSelfAdjoint (Ultra.operator V (reset a X Z hd)) := by
  refine (Ultra.operator_adjoint (A := reset a X Z hd) (B := reset a X Z hd) V ?_).symm
  exact .of_forall fun _ => (Hole.Project.T_star _ _ _).symm

private theorem reset_row_commute (b : ℕ → Reading) (p : Index)
    (hb : ∀ k ∈ (b p.1).s, planePosition (a p.1) k.1 ∉ X) :
    Commute ((Reading.multiplier b).val p) ((reset a X Z hd).val p) := by
  let D := Patch.total p
  let R := Law.bits a X p
  let u := Hole.Assembly.single (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits_le a Z p)
  let d (x : UniqueCFT.Entropy.Pattern D) := ((b p.1).wave p x : ℂ)
  let e := toEuclideanCLM (𝕜 := ℂ) (n := UniqueCFT.Entropy.Pattern D)
  change e (diagonal d) * e (Hole.Project.entries D R u) =
    e (Hole.Project.entries D R u) * e (diagonal d)
  rw [← map_mul, ← map_mul]
  apply congrArg e
  ext x y
  rw [diagonal_mul, mul_diagonal, Hole.Project.entries_apply]
  split_ifs with h
  · have he : d x = d y := by
      by_cases hs : (b p.1).s ⊆ Patch.total p
      · have hs' : Disjoint R (b p.1).s :=
          Finset.disjoint_right.mpr fun k hk hk' => hb k hk ((Law.mem_bits a X p k).mp hk').2
        have hr := Hole.Assembly.restrict_eq hs hs' h
        simp only [d, Reading.wave, dite_eq_left hs, hr]
      · simp only [d, Reading.wave, dite_eq_right hs]
    rw [he, mul_comm]
  · simp

theorem reset_commute {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hv : (V : Filter Index) ≤ mesh U) {b : ℕ → Reading}
    (hb : ∀ᶠ i in U, ∀ k ∈ (b i).s, planePosition (a i) k.1 ∉ X) :
    Commute (Ultra.operator V (Reading.multiplier b)) (Ultra.operator V (reset a X Z hd)) := by
  have hs : ∀ᶠ p in mesh U, ∀ k ∈ (b p.1).s, planePosition (a p.1) k.1 ∉ X :=
    eventually_mesh.mpr (hb.mono fun _ hi => .of_forall fun _ => .of_forall fun _ => hi)
  let A := Reading.multiplier b
  let B := reset a X Z hd
  let C : Ultra.operators Wave.Layer := ⟨fun p => A.val p * B.val p, 1, fun p =>
    (norm_mul_le _ _).trans (by
      simpa only [one_mul] using
        mul_le_mul (Reading.multiplier_norm b p) (reset_norm a X Z hd p)
          (norm_nonneg _) zero_le_one)⟩
  have hc : Ultra.operator V C = Ultra.operator V A * Ultra.operator V B :=
    Ultra.operator_mul V (.of_forall fun _ => rfl)
  have hc' : Ultra.operator V C = Ultra.operator V B * Ultra.operator V A :=
    Ultra.operator_mul V ((hs.filter_mono hv).mono fun p hp => (reset_row_commute a X Z hd b p hp).eq)
  exact hc.symm.trans hc'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
end
