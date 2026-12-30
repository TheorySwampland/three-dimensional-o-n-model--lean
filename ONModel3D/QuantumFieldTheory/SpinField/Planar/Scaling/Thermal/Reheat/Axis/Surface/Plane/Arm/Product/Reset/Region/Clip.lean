module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Operator.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Finite.Basic

/-! Bounded exterior multipliers commute with a controlled reset.
The finite clipping factor is one such multiplier for a disjoint hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset

open Planar.Recovery.Plane
open Equator.Plane (data)
open Planar.Recovery.Plane.Arm.Product.Reset.Finite (u v clip_mem)

open Critical Filter Matrix Finset
open Equator.Loop.Time.Light
open scoped Matrix.Norms.L2Operator

variable (β : ℕ → Length.Band)

variable (a : ℕ → Spacing) (X Z : Set ℂ)

theorem reset_outside (hd : Disjoint X Z) (V : Ultrafilter Index)
    (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1) (ho : Law.Outside V a X f) :
    Commute (Law.op V f hf) (Ultra.operator V (reset β a X Z hd)) := by
  let B := reset β a X Z hd
  let F := Law.seq f hf
  let Q : Ultra.operators Wave.Layer := ⟨fun p => F.val p * B.val p, 1, fun p =>
    (norm_mul_le _ _).trans (by
      change ‖Law.row f p‖ * ‖(reset β a X Z hd).val p‖ ≤ 1
      simpa only [one_mul] using mul_le_mul (Law.norm_row f hf p) (reset_norm β a X Z hd p)
        (norm_nonneg _) zero_le_one)⟩
  have h₁ : Ultra.operator V Q = Ultra.operator V F * Ultra.operator V B :=
    Ultra.operator_mul V (.of_forall fun _ => rfl)
  have h₂ : Ultra.operator V Q = Ultra.operator V B * Ultra.operator V F := by
    apply Ultra.operator_mul V
    filter_upwards [ho] with p hp
    let u := Hole.Assembly.single (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits_le a Z p)
    let e := toEuclideanCLM (𝕜 := ℂ) (n := Law.Words p)
    change e (diagonal fun w => (f p w : ℂ)) * e (Hole.Project.entries _ _ u) =
      e (Hole.Project.entries _ _ u) * e (diagonal fun w => (f p w : ℂ))
    rw [← map_mul, ← map_mul]
    apply congrArg e
    ext x y
    rw [diagonal_mul, mul_diagonal, Hole.Project.entries_apply]
    split_ifs with h
    · rw [hp x y h, mul_comm]
    · simp
  exact h₁.symm.trans h₂

variable (Y : Set ℂ)

def clip : Law.FunctionSpace :=
  fun p w => Planar.Recovery.Plane.Arm.Product.Reset.Finite.clip
    (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits_le a Z p) (Law.bits a Y p) w

theorem clip_bound (p : Index) (w : Law.Words p) : |clip β a X Z Y p w| ≤ 1 := by
  have h := clip_mem (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits_le a Z p) (Law.bits a Y p) w
  exact (abs_of_nonneg h.1).trans_le h.2

theorem clip_outside (V : Ultrafilter Index) (h : Disjoint (X ∪ Z) Y) :
    Law.Outside V a Y (clip β a X Z Y) := by
  refine .of_forall fun p x y hxy => ?_
  let μ := data (Surface.sample (β p.1) p.2.1)
  let Xb := Law.bits a X p
  let Yb := Law.bits a Y p
  let Zb := Law.bits a Z p
  let Bb := Patch.total p \ (Xb ∪ Yb)
  have hYZ : Disjoint Yb (Xb ∪ Zb) := by
    change Disjoint (Law.bits a Y p) (Law.bits a X p ∪ Law.bits a Z p)
    rw [← Law.bits_union]
    exact (Law.bits_disjoint a (X ∪ Z) Y p h).symm
  have hYB : Disjoint Yb (Xb ∪ Bb) := by
    refine disjoint_union_right.mpr ⟨hYZ.mono_right subset_union_left, disjoint_left.mpr ?_⟩
    exact fun k hk hk' => (mem_sdiff.mp hk').2 (mem_union_right _ hk)
  have hX := Law.bits_le a X p
  have hZ := Law.bits_le a Z p
  have hu : u μ hX hZ x = u μ hX hZ y :=
    Hole.Assembly.single_fixed μ hX hZ hYZ hxy
  have hv : v μ hX Yb x = v μ hX Yb y :=
    Hole.Assembly.single_fixed μ hX (sdiff_subset : Bb ⊆ Patch.total p) hYB hxy
  change Planar.Recovery.Plane.Arm.Product.Reset.Finite.clip μ hX hZ Yb x =
    Planar.Recovery.Plane.Arm.Product.Reset.Finite.clip μ hX hZ Yb y
  rw [Planar.Recovery.Plane.Arm.Product.Reset.Finite.clip, Planar.Recovery.Plane.Arm.Product.Reset.Finite.clip, hu, hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset
end
