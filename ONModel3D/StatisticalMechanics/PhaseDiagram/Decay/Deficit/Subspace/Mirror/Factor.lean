module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.History.Sample
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small.Past

/-! Separating products of overlaps into pairs of front readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Table.Moment

variable {N : ℕ+} {p : ℤ} {I : Type} [Fintype I]

/-- A front reading, including possible dependence on the mirror itself. -/
structure Front (p : ℤ) (F : SpinConfiguration N → ℝ) : Prop where
  continuous : Continuous F
  support : DependsOn F {x | p ≤ x 0}

namespace Front

theorem const (c : ℝ) : Front (N := N) p (fun _ => c) :=
  ⟨continuous_const, fun _ _ _ => rfl⟩

theorem mul {F G : SpinConfiguration N → ℝ} (h : Front p F) (h' : Front p G) :
    Front p (fun σ => F σ * G σ) :=
  ⟨h.continuous.mul h'.continuous, fun _ _ he =>
    congrArg₂ (· * ·) (h.support he) (h'.support he)⟩

theorem bounded {F : SpinConfiguration N → ℝ} (h : Front p F) : Bounded F :=
  continuous_bound h.continuous

end Front

/-- A finite sum of products of front readings in the two independent draws. -/
def Factors (p : ℤ) (Z : SpinConfiguration N × SpinConfiguration N → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (F G : I → SpinConfiguration N → ℝ),
    (∀ i, Front p (F i)) ∧ (∀ i, Front p (G i)) ∧
      ∀ z, Z z = ∑ i, F i z.1 * G i z.2

namespace Factors

variable {Z W : SpinConfiguration N × SpinConfiguration N → ℝ}

theorem one : Factors (N := N) p (fun _ => 1) :=
  ⟨Unit, inferInstance, fun _ _ => 1, fun _ _ => 1, fun _ => .const _,
    fun _ => .const _, fun _ => by simp⟩

theorem left {F : SpinConfiguration N → ℝ} (h : Front p F) :
    Factors p (fun z => F z.1) :=
  ⟨Unit, inferInstance, fun _ => F, fun _ _ => 1, fun _ => h,
    fun _ => .const _, fun _ => by simp⟩

theorem right {F : SpinConfiguration N → ℝ} (h : Front p F) :
    Factors p (fun z => F z.2) :=
  ⟨Unit, inferInstance, fun _ _ => 1, fun _ => F, fun _ => .const _,
    fun _ => h, fun _ => by simp⟩

theorem add (h : Factors p Z) (h' : Factors p W) : Factors p (fun z => Z z + W z) := by
  obtain ⟨I, _, F, G, hf, hg, hz⟩ := h
  obtain ⟨J, _, U, V, hu, hv, hw⟩ := h'
  refine ⟨I ⊕ J, inferInstance, Sum.elim F U, Sum.elim G V, ?_, ?_, ?_⟩
  · exact Sum.rec hf hu
  · exact Sum.rec hg hv
  · intro z
    beta_reduce
    rw [hz, hw, Fintype.sum_sum_type]
    rfl

theorem mul (h : Factors p Z) (h' : Factors p W) : Factors p (fun z => Z z * W z) := by
  obtain ⟨I, _, F, G, hf, hg, hz⟩ := h
  obtain ⟨J, _, U, V, hu, hv, hw⟩ := h'
  refine ⟨I × J, inferInstance, fun i σ => F i.1 σ * U i.2 σ,
    fun i σ => G i.1 σ * V i.2 σ, fun i => (hf i.1).mul (hu i.2),
    fun i => (hg i.1).mul (hv i.2), fun z => ?_⟩
  beta_reduce
  rw [hz, hw, Fintype.sum_prod_type, sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem pow (h : Factors p Z) (n : ℕ) : Factors p (fun z => Z z ^ n) := by
  induction n with
  | zero => simpa using one (N := N) (p := p)
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem pair {F : I → SpinConfiguration N → ℝ} (hF : ∀ i, Front p (F i)) :
    Factors p (Table.Moment.pair (fun σ i => F i σ)) :=
  ⟨I, inferInstance, F, F, hF, hF, fun _ => rfl⟩

theorem overlap {F : I → SpinConfiguration N → ℝ} {H : SpinConfiguration N → ℝ}
    (hF : ∀ i, Front p (F i)) (hH : Front p H) :
    Factors p (Table.Moment.overlap (fun σ i => F i σ) H) :=
  ((pair hF).add (left hH)).add (right hH)

end Factors

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
