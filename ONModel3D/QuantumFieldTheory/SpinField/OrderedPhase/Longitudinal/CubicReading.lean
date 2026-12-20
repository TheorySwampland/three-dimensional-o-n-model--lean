module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisReading
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Perturb
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The two linear maps on cubic coefficients for longitudinal-zero/short.md,
lines 30–48, and longitudinal-zero/proof.md, lines 114–122.
Multiplication by a further axis raises the degree bound from three to four. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

variable {N : ℕ+} {U V : Spin N → ℝ}

def cubicReading (U : Spin N → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Spin N → ℝ) where
  toFun a := cubic a ∘ U
  map_add' a b := by
    funext s
    simp only [Function.comp_apply, cubic, Pi.add_apply]
    ring
  map_smul' c a := by
    funext s
    simp only [Function.comp_apply, cubic, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem cubicReading_apply (U : Spin N → ℝ) (a : Fin 4 → ℝ) :
    cubicReading U a = cubic a ∘ U := rfl

theorem cubicReading_single (U : Spin N → ℝ) (k : Fin 4) :
    cubicReading U (Pi.single k 1) = U ^ k.val := by
  funext s
  rw [cubicReading_apply, Function.comp_apply, Pi.pow_apply]
  fin_cases k <;> norm_num [cubic, Pi.single_apply]

theorem cubicReading_base (U : Spin N → ℝ) :
    cubicReading U base = (fun _ => (1 : ℝ) / 2) + (1 / 4 : ℝ) • U := by
  funext s
  rw [cubicReading_apply, Function.comp_apply, cubic_base, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

theorem cubicReading_sum (U : Spin N → ℝ) (a : Fin 4 → ℝ) :
    cubicReading U a = ∑ k : Fin 4, a k • U ^ k.val := by
  have he : (∑ k : Fin 4, a k • (Pi.single k 1 : Fin 4 → ℝ)) = a := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  simpa only [map_sum, map_smul, cubicReading_single] using (congrArg (cubicReading U) he).symm

theorem degree_cubicReading (hU : DegreeLE 1 U) (a : Fin 4 → ℝ) :
    DegreeLE 3 (cubicReading U a) := by
  rw [cubicReading_sum]
  refine (DegreeLE.sum Finset.univ (f := fun k : Fin 4 => fun s => a k * U s ^ k.val)
    (fun k _ => ((hU.pow k.val).mono (by omega)).smul (a k))).congr ?_
  intro s
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]

def axisCubic (V U : Spin N → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Spin N → ℝ) :=
  (LinearMap.mulLeft ℝ V).comp (cubicReading U)

theorem axisCubic_apply (V U : Spin N → ℝ) (a : Fin 4 → ℝ) :
    axisCubic V U a = V * cubicReading U a := rfl

theorem axisCubic_single (V U : Spin N → ℝ) (k : Fin 4) :
    axisCubic V U (Pi.single k 1) = V * U ^ k.val := by
  rw [axisCubic_apply, cubicReading_single]

theorem axisCubic_sum (V U : Spin N → ℝ) (a : Fin 4 → ℝ) :
    axisCubic V U a = ∑ k : Fin 4, a k • (V * U ^ k.val) := by
  rw [axisCubic_apply, cubicReading_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul_comm _ _ _

theorem degree_axisCubic (hV : DegreeLE 1 V) (hU : DegreeLE 1 U) (a : Fin 4 → ℝ) :
    DegreeLE 4 (axisCubic V U a) :=
  hV.mul (degree_cubicReading hU a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
