module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Region

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse

open Matrix
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open scoped Matrix.Norms.L2Operator

variable {s : Finset Bit} {p : Index}

theorem act_bound (M : Matrix (Row s) (Row s) ℂ) (p : Index) : ‖act s M p‖ ≤ ‖M‖ := by
  by_cases h : s ⊆ Patch.total p
  · rw [act_of_subset M h,norm_onRegion]
  simp [act,h]

private theorem sample_coord (h : s ⊆ Patch.total p) (b : Row s) (x : Row (Patch.total p)) :
    (Plane.sampleAtom p b).ofLp x = if Wave.restrictBits h x = b then Wave.state.val p x else 0 := by
  rw [Plane.sampleAtom,dite_eq_left h]

private theorem unit_sample (h : s ⊆ Patch.total p) (a b c : Row s) :
    Wave.onRegion h (Matrix.single a b 1) (Plane.sampleAtom p c) =
      if b = c then Wave.onRegion h (Matrix.single a b 1) (Wave.state.val p) else 0 := by
  by_cases hbc : b = c
  · rw [ite_eq_left hbc]
    ext q
    change (Wave.onRegion h (Matrix.single a b 1) (Plane.sampleAtom p c)).ofLp q = _
    rw [single_coord,single_coord,sample_coord h,replace_restrict,ite_eq_left hbc]
  rw [ite_eq_right hbc]
  ext q
  change (Wave.onRegion h (Matrix.single a b 1) (Plane.sampleAtom p c)).ofLp q = 0
  rw [single_coord,sample_coord h,replace_restrict,ite_eq_right hbc,ite_self]

/-- The action on a fixed input cylinder uses the corresponding matrix column. -/
theorem column (h : s ⊆ Patch.total p) (M : Matrix (Row s) (Row s) ℂ) (b : Row s) :
    Wave.onRegion h M (Plane.sampleAtom p b) =
      ∑ a : Row s, M a b • Wave.onRegion h (Matrix.single a b 1) (Wave.state.val p) := by
  have hM : M = ∑ x : Row s, ∑ y : Row s, M x y • Matrix.single x y 1 := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro y _ hy
        simp [hy]
      · simp
    · intro x _ hx
      simp [hx]
    · simp
  rw [← regionHom_apply]
  nth_rw 1 [hM]
  simp only [map_sum,map_smul,sum_apply,smul_apply,
    regionHom_apply,unit_sample]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single b]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse
end
