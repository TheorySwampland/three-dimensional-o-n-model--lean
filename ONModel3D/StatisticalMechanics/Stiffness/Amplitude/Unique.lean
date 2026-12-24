module

public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Constant
public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Rotation
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.TransverseLower

/-! For at least two spin components the amplitude is determined by the state and
its axis, and rotating both leaves it unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open Filter MeasureTheory Amplitude PhaseDiagram
open QuantumFieldTheory.SpinField.OrderedPhase
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β A B : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {e : Spin N}

/-- The transverse directions determine the amplitude. No hypothesis on the
state is needed beyond the two expansions. -/
theorem HasSpinAmplitude.unique (h : HasSpinAmplitude ν e A) (hN : 2 ≤ N.val)
    (h' : HasSpinAmplitude ν e B) : A = B := by
  obtain ⟨b, hb, ht⟩ := exists_unit_transverse hN e
  have hz : ⟪e.val, b⟫_ℝ = 0 := by rw [← ht, inner_transverse]
  obtain ⟨F, hF, hl⟩ := h b b
  obtain ⟨F', hF', hl'⟩ := h' b b
  have he := coefficient_unique hF hF' hl hl'
  rw [hz, mul_zero, sub_zero, real_inner_self_eq_norm_sq, hb, one_pow, mul_one, mul_one] at he
  exact Complex.ofReal_inj.mp he

/-- The amplitude of the rotated state about the rotated axis. -/
theorem HasSpinAmplitude.eq_of_rotate (h : HasSpinAmplitude ν e A) (hN : 2 ≤ N.val)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (h' : HasSpinAmplitude (rotateLaw U ν) (rotatePoint U e) B) : A = B :=
  h.unique hN ((hasSpinAmplitude_rotate_iff U).mp h')

theorem existsUnique_spinAmplitude (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν)
    (hs : HasSpinSymbols ν) (e : Spin N) (hm : 0 < spontaneousMagnetization N β)
    (he : magnetization ν = spontaneousMagnetization N β • e.val) :
    ∃! A : ℝ, HasSpinAmplitude ν e A := by
  obtain ⟨A, _, _, _, h⟩ := hasSpinAmplitude hN hβ hν hs e hm he
  exact ⟨A, h, fun _ h' => h'.unique hN h⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
