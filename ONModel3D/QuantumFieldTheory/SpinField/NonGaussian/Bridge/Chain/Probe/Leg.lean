module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Subset

/-! Encode arbitrary repeated positive and negative legs by causal source directions. Each probe contributes exactly two legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe

open MeasureTheory Occupation
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {q r w : I → ℝ} {a b x : I} {p n : I → ℕ}
    {T : Table I} {k m : ℕ}

open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (projection mean continuous_projection)
open StatisticalMechanics.LayerBridge.Capacity (mean_add mean_const_mul)
open Prediction hiding unit
open Projection
open scoped ComplexConjugate

open StatisticalMechanics.LeeYang
open LeeYang.Truncation
open scoped Topology

def Legs (q : I → ℝ) (p n : I → ℕ) (k : ℕ) : Prop :=
  ∃ l : List (Beam I), l.length = k ∧ (∀ v ∈ l, v ∈ causal I 0) ∧
    ∀ σ, tags 0 l σ = (-Complex.I)^k * Clone.term q p n (XY.points I σ)

omit [DecidableEq I] in
theorem empty_legs (q : I → ℝ) : Legs q 0 0 0 :=
  ⟨[],rfl,by simp,fun _ => by simp [tags,Clone.term_zero]⟩

theorem Legs.plus (h : Legs q p n k) (a : I) : Legs q (p+unit a) n (k+1) := by
  obtain ⟨l,hl,hm,he⟩ := h
  refine ⟨pole q a 1::l,by simp [hl],?_,fun σ => ?_⟩
  · exact List.forall_mem_cons.mpr ⟨pole_causal _ _ (by norm_num),hm⟩
  rw [show unit a = Clone.single a from rfl,Clone.term_left]
  change signal 0 (pole q a 1) σ * tags 0 l σ = _
  rw [plus_signal,he,pow_succ]
  ring

theorem Legs.minus (h : Legs q p n k) (a : I) : Legs q p (n+unit a) (k+1) := by
  obtain ⟨l,hl,hm,he⟩ := h
  refine ⟨pole q a (-1)::l,by simp [hl],?_,fun σ => ?_⟩
  · exact List.forall_mem_cons.mpr ⟨pole_causal _ _ (by norm_num),hm⟩
  rw [show unit a = Clone.single a from rfl,Clone.term_right]
  change signal 0 (pole q a (-1)) σ * tags 0 l σ = _
  rw [minus_signal,he,pow_succ]
  ring

variable {J : Type} [DecidableEq J] {S U : Finset J} {j : J}
    {Y : J → I} {L : (I → ℕ) → (I → ℕ) → ℝ}

theorem double_legs (q : I → ℝ) (Y : J → I) (S : Finset J) (U : Finset J) :
    Legs q (doubled Y U) (doubled Y S) (2*U.card + 2*S.card) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,mul_zero,add_zero,show doubled Y ∅ = 0 by simp [doubled]]
    induction U using Finset.induction_on with
    | empty => simpa [doubled] using empty_legs q
    | @insert j U hj ih =>
      rw [doubled,Finset.sum_insert hj,add_comm,Finset.card_insert_of_notMem hj,Nat.mul_succ,
        double,← add_assoc]
      exact (ih.plus (Y j)).plus _
  | @insert j S hj ih =>
    rw [show doubled Y (insert j S) = double (Y j) + doubled Y S from Finset.sum_insert hj,
      add_comm (double (Y j)),Finset.card_insert_of_notMem hj,Nat.mul_succ,
      double,← add_assoc,← add_assoc]
    exact (ih.minus (Y j)).minus _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe
end
