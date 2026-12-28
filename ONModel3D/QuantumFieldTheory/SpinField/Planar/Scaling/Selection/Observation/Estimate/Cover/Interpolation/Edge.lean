module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Bound

/-! A collar of nine empty lattice layers leaves six empty layers
of cubics. Enlarging the interpolation box then leaves the test
unchanged, so the centered Hessian identity holds on the full lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

open OrderedPhase.Wick (axisDerivative)
open Ward.Cubic (poly)

variable {M N : ℕ} {f : Site → ℝ}

theorem edge (a : Spacing) (hM : 9 ≤ M) (hf : ∀ y ∉ box (M-9), f y = 0) :
    ∀ z ∉ box (M-6), poly a f z = 0 := by
  intro z hz
  have he (y : Site) (hy : y-z ∈ box 3) : f y = 0 := by
    refine hf y fun h => hz ?_
    have hu : ‖z-y‖ ≤ (3:ℝ) := by
      rw [norm_sub_rev]
      simpa only [Nat.cast_ofNat] using mem_box_norm.mp hy
    refine mem_box_norm.mpr ((norm_le_norm_sub_add z y).trans
      ((add_le_add hu (mem_box_norm.mp h)).trans ?_))
    exact_mod_cast (show 3+(M-9) ≤ M-6 by omega)
  funext p
  have ha : ∀ y, y-z ∈ box 3 → f y = 0 + ∑ i : Fin 3, 0 * point a y i := by
    simpa using he
  simpa using (Ward.Cubic.affine (c := fun _ => 0) ha p)

theorem extend_eq (a : Spacing) (hM : 9 ≤ M) (hf : ∀ y ∉ box (M-9), f y = 0)
    (hN : M ≤ N) : extend a M f = extend a N f := by
  ext p
  rw [extend_apply,extend_apply]
  refine sum_subset (fun _ h => mem_box_norm.mpr
    ((mem_box_norm.mp h).trans (Nat.cast_le.mpr hN))) ?_
  intro z _ hz
  have he : z ∉ box (M-6) :=
    fun h => hz (mem_box_norm.mpr ((mem_box_norm.mp h).trans (Nat.cast_le.mpr (Nat.sub_le ..))))
  rw [edge a hM hf z he,Pi.zero_apply,mul_zero]

theorem hessian_all (a : Spacing) (hM : 9 ≤ M) (hf : ∀ y ∉ box (M-9), f y = 0)
    (y : Site) (i j : Fin 3) :
    fderiv ℝ (axisDerivative j (extend a M f)) (point a y) (Pi.single i 1) =
      diff a i (diff a j f) y := by
  let N := max M ⌈‖y‖⌉₊
  have hy : y ∈ box N := mem_box_norm.mpr ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..)))
  rw [extend_eq a hM hf (le_max_left M ⌈‖y‖⌉₊)]
  exact hessian a f hy i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
