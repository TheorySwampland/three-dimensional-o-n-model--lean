module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Range
import Mathlib.Tactic.Module

/-! # The special conformal action on a single magnetic leg -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet

open Filter Tier Grading QFTInfra.Foundation
open Tier.Ward (Velocity)
open scoped ContDiff InnerProductSpace Topology Classical

variable {W H : Type} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Tier.Ward.Velocity
open QFTInfra.CFT (axis)
open Matrix

variable (F : Section W H) {A : Action W} {δ d : ℝ} {x : W} {z : Point 2}

def atom (z : Point 2) : W →ₗ[ℝ] Range F where
  toFun x := ⟨F.val x z,by
    by_cases hz : Good z
    · exact ⟨point x hz,rfl⟩
    rw [(F.property x z).2 hz]
    exact Submodule.zero_mem _⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

theorem atom_val (z : Point 2) (x : W) : (atom F z x).val = F.val x z := rfl

theorem atom_lift (x : W) (hz : Good z) :
    atom F z x = lift F (point x hz) := rfl

variable {F}

theorem Balanced.atom_D (hb : Balanced A δ F) (ha : A.Law) (x : W) (hz : Good z) :
    ((onRange F A δ).D (atom F z x)).val =
      F.val (A.D x) z + fderiv ℝ (F.val x) z z + δ • F.val x z := by
  rw [atom_lift F x hz,hb.lift_D ha]
  exact advance_eq A δ D F x hz

theorem Balanced.atom_K (hb : Balanced A δ F) (x : W) (i : Fin 3) (hz : Good z) :
    ((onRange F A δ).K i (atom F z x)).val =
      F.val (A.K i x) z + fderiv ℝ (F.val x) z ((K i).field z) +
        (-2*δ*z i) • F.val x z := by
  rw [atom_lift F x hz,hb.lift_K]
  exact advance_eq A δ (K i) F x hz

theorem Balanced.atom_M (hb : Balanced A δ F) (ha : A.Law) (x : W)
    (i j : Fin 3) (hz : Good z) :
    ((onRange F A δ).M i j (atom F z x)).val =
      F.val (A.M i j x) z + fderiv ℝ (F.val x) z ((M i j).field z) := by
  rw [atom_lift F x hz,hb.lift_M ha,action_M]
  simpa only [value,act,rate,zero_smul,add_zero] using! advance_eq A δ (M i j) F x hz

theorem magnetic_velocity (i : Fin 3) (z : Point 2) :
    (K i).field z = (∑ j, z j • (M i j).field z) - z i • z := by
  have h : (∑ j, z j • axis (d := 2) j) = z := by
    funext k
    simp [Finset.sum_apply,axis,Pi.single_apply]
  rw [special_value]
  simp only [Velocity.rotation,smul_sub,smul_smul,Finset.sum_sub_distrib,← Finset.sum_smul,
    Geometry.radius_sq,dotProduct]
  have h' : (∑ j, (z j * z i) • axis (d := 2) j) = z i • z := by
    simp only [mul_comm _ (z i),← smul_smul,← Finset.smul_sum,h]
  rw [h']
  module

theorem Balanced.atom_lower (hb : Balanced A δ F) (ha : A.Law) (hp : A.Primary d x)
    (hz : Good z) (i : Fin 3) :
    let R := onRange F A δ
    R.K i (atom F z x) =
      (∑ j, z j • (R.M i j (atom F z x) - atom F z (A.M i j x))) -
        z i • R.D (atom F z x) + ((d-δ)*z i) • atom F z x := by
  dsimp only
  apply Subtype.ext
  simp only [Submodule.coe_add,Submodule.coe_sub,Submodule.coe_smul_of_tower,
    Submodule.coe_sum,hb.atom_K x i hz,hb.atom_M ha x _ _ hz,hb.atom_D ha x hz,hp.kill,hp.eigen,
    map_zero,map_smul,Pi.zero_apply,Pi.smul_apply,magnetic_velocity,map_sub,map_sum]
  simp only [atom_val,add_sub_cancel_left]
  module

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet
end
