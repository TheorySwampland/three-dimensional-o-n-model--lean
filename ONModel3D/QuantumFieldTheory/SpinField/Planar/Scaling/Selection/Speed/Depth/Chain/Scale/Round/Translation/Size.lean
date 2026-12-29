module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Round.Translation.Size.Weight
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.TileDerivativeBasic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Channel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale

open Critical Observation QFTInfra.Foundation LineDeriv
open Stress.Fixed.Construction.Mesh
open OrderedPhase.Wick (axisDerivative)

private theorem generator_shifted_coordinates (i : Site) (f : RealTest) :
    generator (Seed.shifted i f) =
      Seed.shifted i (generator f) - ∑ j : Fin 3, (i j : ℝ) • Seed.shifted i (axisDerivative j f) := by
  let v := Root.embed i
  have hv : ∑ j : Fin 3, v j • (Pi.single j 1 : Point 2) = v := by
    simp_rw [← Pi.single_smul, smul_eq_mul, mul_one]
    exact Finset.univ_sum_single v
  have he : lineDerivOp v f = ∑ j : Fin 3, v j • axisDerivative j f := calc
    _ = lineDerivOp (∑ j : Fin 3, v j • (Pi.single j 1 : Point 2)) f :=
      congrArg (fun u : Point 2 => lineDerivOp u f) hv.symm
    _ = _ := by
      rw [lineDerivOp_left_sum]
      simp only [lineDerivOp_left_smul, axisDerivative, lineDerivOpCLM_apply]
  rw [generator_shifted, he]
  simp only [Seed.shifted, map_sub, map_sum, map_smul]
  rfl

private theorem iterated_shifted_size (r : ℕ) (f : RealTest) :
    ∃ C ≥ 0, ∀ i : Site, testSize ((generator^r) (Seed.shifted i f)) ≤ C * (1+‖i‖)^(4+r) := by
  induction r generalizing f with
  | zero =>
    refine ⟨2^4 * testSize f, mul_nonneg (by positivity) (apply_nonneg _ _), fun i => ?_⟩
    simpa only [pow_zero, one_apply_eq_self, Nat.add_zero, mul_comm, mul_left_comm, mul_assoc]
      using shifted_size i f
  | succ r ih =>
    obtain ⟨C, hC, hgen⟩ := ih (generator f)
    choose D hD haxis using fun j : Fin 3 => ih (axisDerivative j f)
    refine ⟨C + ∑ j, D j, add_nonneg hC (Finset.sum_nonneg fun j _ => hD j), fun i => ?_⟩
    let W := 1+‖i‖
    have hW : 1 ≤ W := le_add_of_nonneg_right (norm_nonneg i)
    have hpow : W^(4+r) ≤ W^(4+(r+1)) := pow_le_pow_right₀ hW (by omega)
    have hbase : testSize ((generator^r) (Seed.shifted i (generator f))) ≤ C * W^(4+(r+1)) :=
      (hgen i).trans (mul_le_mul_of_nonneg_left hpow hC)
    have hterm (j : Fin 3) :
        testSize ((i j : ℝ) • (generator^r) (Seed.shifted i (axisDerivative j f))) ≤
          D j * W^(4+(r+1)) := by
      have hj := norm_le_pi_norm (Root.embed i) j
      change ‖(i j : ℝ)‖ ≤ ‖Root.embed i‖ at hj
      have he : ‖Root.embed i‖ = ‖i‖ := Grid.norm_embed i
      have hj' : ‖(i j : ℝ)‖ ≤ W :=
        (hj.trans_eq he).trans (le_add_of_nonneg_left zero_le_one)
      rw [map_smul_eq_mul]
      calc
        _ ≤ W * (D j * W^(4+r)) :=
          mul_le_mul hj' (haxis j i) (apply_nonneg _ _) (zero_le_one.trans hW)
        _ = _ := by rw [Nat.add_succ, pow_succ]; ring
    rw [pow_succ, mul_apply_eq_comp, generator_shifted_coordinates, map_sub, map_sum]
    simp_rw [map_smul]
    refine (map_sub_le_add testSize _ _).trans ?_
    calc
      _ ≤ C * W^(4+(r+1)) + ∑ j, D j * W^(4+(r+1)) :=
        add_le_add hbase ((Finset.map_sum_le_sum _ _ _).trans (Finset.sum_le_sum fun j _ => hterm j))
      _ = _ := by rw [← Finset.sum_mul, ← add_mul]

/-- The translated test and its first two logarithmic derivatives are
uniformly bounded by a sixth power of one plus the displacement. -/
theorem shifted_sizes (ψ : RealTest) :
    ∃ C ≥ 0, ∀ i : Site,
      testSize (Seed.shifted i ψ) ≤ C * (1+‖i‖)^6 ∧
      testSize (generator (Seed.shifted i ψ)) ≤ C * (1+‖i‖)^6 ∧
      testSize (generator (generator (Seed.shifted i ψ))) ≤ C * (1+‖i‖)^6 := by
  obtain ⟨C₀, h₀, hbound₀⟩ := iterated_shifted_size 0 ψ
  obtain ⟨C₁, h₁, hbound₁⟩ := iterated_shifted_size 1 ψ
  obtain ⟨C₂, h₂, hbound₂⟩ := iterated_shifted_size 2 ψ
  norm_num only [pow_zero, one_apply_eq_self, pow_one, pow_two, mul_apply_eq_comp]
    at hbound₀ hbound₁ hbound₂
  let C := C₀ + C₁ + C₂
  have hC : 0 ≤ C := add_nonneg (add_nonneg h₀ h₁) h₂
  refine ⟨C, hC, fun i => ?_⟩
  let W := 1+‖i‖
  have hW : 1 ≤ W := le_add_of_nonneg_right (norm_nonneg i)
  have hb {a : ℝ} (ha : a ≤ C) {r : ℕ} (hr : r ≤ 6) :
      a * W^r ≤ C * W^6 :=
    (mul_le_mul_of_nonneg_right ha (pow_nonneg (zero_le_one.trans hW) _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW hr) hC)
  exact ⟨(hbound₀ i).trans (hb (by dsimp [C]; linarith only [h₁, h₂]) (by decide)),
    (hbound₁ i).trans (hb (by dsimp [C]; linarith only [h₀, h₂]) (by decide)),
    (hbound₂ i).trans (hb (by dsimp [C]; linarith only [h₀, h₁]) (by decide))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale
end
