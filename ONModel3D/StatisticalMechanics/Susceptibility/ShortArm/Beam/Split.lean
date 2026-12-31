module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Beam.Definition
public import ONModel3D.StatisticalMechanics.LeeYang.Operator
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Exponential
import Mathlib.Tactic.Ring

/-! A transverse real field and a purely imaginary axial field
are a difference of two causal directions. Their sum is prescribed
pointwise, including at the sites where both directions vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Beam

open LeeYang
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt (scale_causal)
open scoped InnerProductSpace

variable {I : Type*} {N : ℕ+} {a : Fin N} {d r : I → ℝ} {b : I → SpinSpace N}

def mixed (a : Fin N) (b : I → SpinSpace N) (r : I → ℝ) := vectors b + beam r a

theorem mixed_neg (a : Fin N) (b : I → SpinSpace N) (r : I → ℝ) :
    mixed a (-b) (-r) = -mixed a b r := by
  funext z
  rcases z with _|⟨i,k⟩
  · simp [mixed]
  by_cases hk : k = a <;> simp [mixed,beam_some,hk,add_comm]

theorem causal_mixed (hb : ∀ i, b i a = 0) (hd : ∀ i, ‖b i‖ + |r i| ≤ d i) :
    beam d a + mixed a b r ∈ causal I a := by
  refine ⟨by simp [mixed],fun i => ?_⟩
  have he : (beam d a + mixed a b r) (some (i,a)) = d i + r i := by
    simp [mixed,beam_some,hb]
  have hle : ‖b i‖ ≤ d i + r i :=
    sub_le_iff_le_add.mp ((sub_eq_add_neg ..).le.trans
      ((add_le_add_right (neg_le_abs (r i)) _).trans (hd i)))
  rw [he]
  refine ⟨(norm_nonneg _).trans hle,le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hle 2)⟩
  rw [← sum_erase_sq (hb i)]
  exact le_of_eq (Finset.sum_congr rfl fun j hj => by
    simp [mixed,beam_some,(Finset.mem_erase.mp hj).1])

variable [Fintype I]

theorem signal_mixed (hb : ∀ i, b i a = 0) (r : I → ℝ) (σ : I → Spin N) :
    signal a (mixed a b r) σ =
      ((∑ i, ⟪b i,(σ i).val⟫_ℝ : ℝ) : ℂ) - Complex.I * (projection r a σ : ℂ) := by
  rw [mixed,signal_add,signal_vectors hb,signal_axis,neg_mul,sub_eq_add_neg]
  rfl

theorem split (hb : ∀ i, b i a = 0) (hd : ∀ i, ‖b i‖ + |r i| ≤ d i) :
    ∃ u v : Axis I N → ℝ, u ∈ causal I a ∧ v ∈ causal I a ∧ u+v = beam d a ∧
      ∀ σ, signal a (u-v) σ =
        ((∑ i, ⟪b i,(σ i).val⟫_ℝ : ℝ) : ℂ) - Complex.I * (projection r a σ : ℂ) := by
  have hu := causal_mixed hb hd
  have hv : beam d a + mixed a (-b) (-r) ∈ causal I a :=
    causal_mixed (fun i => by simp [hb]) (fun i => by simpa using hd i)
  rw [mixed_neg] at hv
  have hh : (0:ℝ) ≤ 1/2 := by norm_num
  refine ⟨_,_,scale_causal hu hh,scale_causal hv hh,?_,?_⟩
  · funext z
    simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
    ring
  intro σ
  refine Eq.trans ?_ (signal_mixed hb r σ)
  refine congrArg (fun w => signal a w σ) ?_
  funext z
  simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Beam
end
