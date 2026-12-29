module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Region

/-! The position and speed bounds enter independently when the lattice
tensor is extended to a continuum potential at the actual integer mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical QFTInfra.Foundation
open Selection.Observation.Estimate
open Discrete.Common
open Discrete.Cover (Layout Sizes horizon)
open Discrete.Cover.Interpolation (horizon_large padding)
open Ward
open Ward.Stream (soft Padded cost marked_norm marked_apart)
open Stress.Fixed.Construction.Response (mesh)

variable {n m H r N : ℕ} {x : Fin n → Site} {v : Fin n → Point 2}
    {a : Spacing} {u h w : ℝ}

theorem experiment (s : Sizes a u h m) (p : Layout m H (horizon a u) x)
    (hh : 32*m ≤ H) (hr : 3*r ≤ m) (hl : u^3/4 < a.val*r)
    (hab : a.val ≤ (mesh N).val) (hba : (mesh N).val ≤ 2*a.val)
    (hb : (mesh N).val ≤ 1) (hw : 128*w ≤ (mesh N).val*m) (hw₀ : 0 ≤ w)
    (hv : ∀ i, ‖v i‖ ≤ (mesh N).val * horizon a u) :
    Probe N m (horizon a u) w u x v (extension (mesh N) H (horizon a u) r x v) := by
  have hM := horizon_large s
  have hf := tensor_regular s p hr hl hab hba hv
  have ho : Padded (mesh N) (horizon a u) (soft r (tensor H x v)) := fun i j => (hf i j).2
  refine ⟨region p hh hw hw₀ (fun i => (tensor_affine p v i).soft (by omega) hr) ho,
    ?_,ho.zero hM,marked_norm _ p,hv,marked_apart p⟩
  intro i j k hk z
  rw [cost,mul_assoc]
  exact (Classical.choose_spec Cubic.bound).2 hb (by omega) (padding hM (ho i j))
    (hf i j).1 k hk z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
