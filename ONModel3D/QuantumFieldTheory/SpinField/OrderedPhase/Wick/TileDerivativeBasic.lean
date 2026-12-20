module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.TestMul
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardEnergyBasic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-! Coordinate derivatives of a scaled partition function. Translation
does not change the bounds and dilation costs one inverse mesh per
derivative. The estimates are uniform in the lattice label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open QFTInfra.Foundation LineDeriv
open Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

def axisDerivative (i : Fin 3) : RealTest →L[ℝ] RealTest :=
  lineDerivOpCLM ℝ RealTest (Pi.single i 1 : Point 2)

theorem axisDerivative_testMul (i : Fin 3) (f g : RealTest) :
    axisDerivative i (testMul f g) =
      testMul (axisDerivative i f) g + testMul f (axisDerivative i g) := by
  have he : ⇑(testMul f g) = ⇑f * ⇑g := funext (testMul_apply f g)
  ext x
  simp only [axisDerivative, lineDerivOpCLM_apply, add_apply, testMul_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, he, fderiv_mul f.differentiableAt g.differentiableAt,
    smul_apply, smul_eq_mul]
  ring

theorem axisDerivative_tile (i : Fin 3) (ψ : RealTest) (ε : ℝ) (hε : 0 < ε) (k : Site) :
    axisDerivative i (tile ψ ε hε k) = ε⁻¹ • tile (axisDerivative i ψ) ε hε k := by
  let T : Point 2 ≃L[ℝ] Point 2 :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 ε⁻¹ (inv_pos.mpr hε).ne')
  let e : Point 2 := Pi.single i 1
  ext x
  change fderiv ℝ (fun y => (⇑ψ ∘ T) (y - latticePoint ε k)) x e =
    ε⁻¹ * fderiv ℝ ψ (T (x - latticePoint ε k)) e
  rw [fderiv_comp_sub (f := ⇑ψ ∘ T), T.comp_right_fderiv]
  change fderiv ℝ ψ (T (x - latticePoint ε k)) (ε⁻¹ • e) = _
  rw [map_smul, smul_eq_mul]

theorem exists_test_derivative_bound (f : RealTest) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 3) (x : Point 2),
      ‖f x‖ ≤ C ∧ ‖axisDerivative i f x‖ ≤ C ∧ ‖axisDerivative i (axisDerivative i f) x‖ ≤ C := by
  let s (g : RealTest) := SchwartzMap.seminorm ℝ 0 0 g
  let A (i : Fin 3) := s f + s (axisDerivative i f) + s (axisDerivative i (axisDerivative i f))
  have hs (g : RealTest) : 0 ≤ s g := apply_nonneg _ _
  have ha (i : Fin 3) : 0 ≤ A i := add_nonneg (add_nonneg (hs _) (hs _)) (hs _)
  refine ⟨(∑ i, A i) + 1, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => ha i)
    zero_lt_one, fun i x => ?_⟩
  have hi : A i ≤ (∑ j, A j) + 1 :=
    (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)
  have h (g : RealTest) : ‖g x‖ ≤ s g := SchwartzMap.norm_le_seminorm ℝ g x
  exact ⟨(h f).trans ((le_add_of_nonneg_right (hs _)).trans
      ((le_add_of_nonneg_right (hs _)).trans hi)),
    (h _).trans ((le_add_of_nonneg_left (hs _)).trans
      ((le_add_of_nonneg_right (hs _)).trans hi)),
    (h _).trans ((le_add_of_nonneg_left (add_nonneg (hs _) (hs _))).trans hi)⟩

theorem exists_tile_derivative_bound (ψ : RealTest) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (hε : 0 < ε) (k : Site) (i : Fin 3) (x : Point 2),
      ‖tile ψ ε hε k x‖ ≤ C ∧ ‖axisDerivative i (tile ψ ε hε k) x‖ ≤ C / ε ∧
      ‖axisDerivative i (axisDerivative i (tile ψ ε hε k)) x‖ ≤ C / ε^2 := by
  obtain ⟨C,hC,H⟩ := exists_test_derivative_bound ψ
  refine ⟨C,hC,fun ε hε k i x => ?_⟩
  obtain ⟨h₀,h₁,h₂⟩ := H i (ε⁻¹ • (x - latticePoint ε k))
  simp only [axisDerivative_tile, map_smul, smul_apply, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hε).le, tile_apply]
  refine ⟨h₀, ?_, ?_⟩
  · rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h₁ hε.le
  · rw [← mul_assoc, ← sq, inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h₂ (sq_nonneg _)

theorem exists_test_lipschitz_bound (v : RealTest) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Point 2, ‖v x - v y‖ ≤ C * ‖x - y‖ := by
  let C := SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.fderivCLM ℝ (Point 2) ℝ v)
  have hc : 0 ≤ C := apply_nonneg _ _
  have he (x : Point 2) : ‖fderiv ℝ v x‖ ≤ C + 1 :=
    (SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.fderivCLM ℝ (Point 2) ℝ v) x).trans
      (le_add_of_nonneg_right zero_le_one)
  exact ⟨C + 1, by positivity, fun x y =>
    (convex_univ : Convex ℝ (Set.univ : Set (Point 2))).norm_image_sub_le_of_norm_fderiv_le
      (fun _ _ => v.differentiableAt) (fun x _ => he x) (Set.mem_univ y) (Set.mem_univ x)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
