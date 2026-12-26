module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.First.Factor

/-! The posterior correction at order one on the ordinary and exceptional regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Finset Table.Partition Terminal
open Table.Moment (Bounded)
open QuantumFieldTheory.SpinField.Critical (spinSymmetric_of_isotropic)

variable {N : ℕ+} {β A ε b C : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {R r k : ℕ} {p : ℤ} {M : Mesh A R r p ε}
    {E : (SpinConfiguration N → ℝ) → ℝ}

theorem Expectation.sub {Ω : Type} [MeasurableSpace Ω] {E : (Ω → ℝ) → ℝ}
    {X Y : Ω → ℝ} (h : Expectation E) (hX : Bounded X) (hY : Bounded Y) :
    E (X - Y) = E X - E Y := by
  let f : Bool → Ω → ℝ := fun a => if a then X else fun σ => -1 * Y σ
  have hf (a) : Bounded (f a) := by
    cases a
    · exact hY.const_mul _
    · exact hX
  have he : X - Y = fun σ => ∑ a, f a σ := by
    funext σ
    simp [f, sub_eq_add_neg]
  rw [he, h.sum _ _ (fun a _ => hf a), Fintype.sum_bool]
  change E X + E (fun σ => -1 * Y σ) = _
  rw [h.smul, neg_one_mul, sub_eq_add_neg]

/-- Both first-order bounds entering the cumulant correction. -/
structure First (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (P : Basis M k b) (E : (SpinConfiguration N → ℝ) → ℝ) (C : ℝ) : Prop where
  ordinary : area A R r p (∅ : Finset (Fin 1)) (correction (state ν.toMeasure) E
    (signalAt i j ν R) (P.projected (signalAt i j ν R)) ∅) ≤ 1
  far : ∀ T : Finset (Fin 1), T.Nonempty →
    area A R r p T (correction (state ν.toMeasure) E (signalAt i j ν R)
      (P.projected (signalAt i j ν R)) T) ≤ (r:ℝ)^(C*T.card)

namespace Basis

variable (P : Basis M k b)

theorem first_eq (h : Setting β ν i j) (hE : Expectation E) :
    area A R r p (∅ : Finset (Fin 1)) (correction (state ν.toMeasure) E
      (signalAt i j ν R) (P.projected (signalAt i j ν R)) ∅) =
      Real.sqrt (∑ x ∈ zone A R r p False,
        E (signalAt i j ν R x - P.projected (signalAt i j ν R) x)^2) := by
  have hs := spinSymmetric_of_isotropic h.state.isotropic
  have hQ := signal_bound i j ν R
  have hV := P.projected_bounded hQ
  have hz : (fun e : Fin 1 => zone A R r p (e ∈ (∅ : Finset (Fin 1)))) =
      fun _ => zone A R r p False := by simp
  rw [area, hz, sum_one]
  refine congrArg Real.sqrt (sum_congr rfl fun x _ => ?_)
  simp only [correction, notMem_empty, ite_false, ite_true, joint_single (Mirror.state_one ν),
    prod_singleton, show (univ : Finset (Fin 1)) = {0} by rfl,
    cumulant_single (Mirror.state_one ν), Mirror.signal_mean hs,
    expectation_state.sub (hQ x) (hV x), P.projected_mean h x, hE.sub (hQ x) (hV x)]
  ring

theorem far_eq (hE : Expectation E) (T : Finset (Fin 1)) (hT : T.Nonempty) :
    area A R r p T (correction (state ν.toMeasure) E
      (signalAt i j ν R) (P.projected (signalAt i j ν R)) T) =
      Real.sqrt (∑ x ∈ zone A R r p True, E (signalAt i j ν R x)^2) := by
  have ht (e : Fin 1) : e ∈ T := by
    obtain ⟨a, ha⟩ := hT
    exact Subsingleton.elim a e ▸ ha
  have hz : (fun e : Fin 1 => zone A R r p (e ∈ T)) = fun _ => zone A R r p True := by
    simp only [ht]
  rw [area, hz, sum_one]
  refine congrArg Real.sqrt (sum_congr rfl fun x _ => ?_)
  simp only [correction, ht, ite_true, sub_zero, joint_single (Mirror.state_one ν),
    prod_singleton, show (univ : Finset (Fin 1)) = {0} by rfl,
    cumulant_single (Mirror.state_one ν), hE.zero]
  ring

end Basis

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
