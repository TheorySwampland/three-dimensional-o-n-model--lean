module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel.Sequence

/-! A normalized window experiment on an arbitrary finite graph with unit radii. The graph carries its own index types, so a weakened environment can vary along a sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed

open MeasureTheory Filter Set
open scoped ENNReal Topology
open LeeYang.Truncation Panel

structure Trial (J : Type) where
  I : Type
  E : Type
  [finite : Fintype I]
  [decidable : DecidableEq I]
  [inhabited : Nonempty I]
  [edges : Fintype E]
  graph : Graph I E
  w : I → ℝ
  W : J → I → ℝ
  V : I → ℝ
  ordinary : 0 ≤ w
  double : 0 ≤ W
  positive : 0 ≤ V
  envelope : ∀ i, W i ≤ V
  unit : variance graph w 1 = 1

attribute [instance] Trial.finite Trial.decidable Trial.inhabited Trial.edges

/-- The free box experiment is a particular finite graph. -/
def ofBox {J : Type} (A : Panel.Trial J) : Trial J :=
  let _ : Nonempty ↥A.box := ⟨⟨0,A.inside⟩⟩
  ⟨↥A.box,_,A.graph,A.w,A.W,A.V,A.ordinary,A.double,A.positive,A.envelope,A.unit⟩

namespace Trial
variable {J : Type} [Fintype J] [DecidableEq J] (A : Trial J)
abbrev power := Projection.power A.graph A.w 1
abbrev law (k : ℕ) := Marks.ensemble A.graph A.w k
abbrev time (k m : ℕ) := Marks.powerTime A.graph A.w A.V k m
abbrev product (S : Finset J) := Marks.total A.W S 1
abbrev moment (k : ℕ) (S : Finset J) := Marks.moment A.graph A.w k A.W S
abbrev component (S : Finset J) (j k : ℕ) := Marks.part A.graph A.w A.W S j k
abbrev read (S : Finset J) := Panel.background A.graph A.W S
abbrev joint (k : ℕ) (S : Finset J) := mixed A.graph A.w k A.W S
def left (k : ℕ) (S : Finset J) := ∫ r, A.read S r ∂A.law k
def remainder (k : ℕ) (U S : Finset J) :=
  ∫ r, A.product U r * (A.read S 1 - A.read S r) ∂A.law k

omit [DecidableEq J] [Fintype J] in
theorem power_bound (k : ℕ) : 0 ≤ A.power k ∧ A.power k ≤ 1 :=
  ⟨family_nonneg A.graph A.ordinary k 1,Marks.unit_family A.graph A.ordinary A.unit k
    zero_le_one le_rfl⟩

omit [DecidableEq J] [Fintype J] in
theorem power_one : A.power 1 = 1 := (Projection.power_one ..).trans A.unit

omit [DecidableEq J] [Fintype J] in
theorem power_split : LeeYang.Truncation.pack A.power ∈ LeeYang.splitClosure :=
  packed_split _ A.ordinary _

omit [DecidableEq J] [Fintype J] in
theorem time_bound (k m : ℕ) : A.time k m ≤ (2^m * 2)^k * (1 + A.time 1 m) :=
  Marks.powerTime_bound A.graph A.ordinary A.unit A.positive _ _

omit [DecidableEq J] [Fintype J] in
theorem moment_bound (k : ℕ) (S : Finset J) :
    0 ≤ A.moment k S ∧ A.moment k S ≤ A.time k S.card :=
  ⟨Marks.moment_nonneg _ _ _ A.double _,Marks.moment_le _ A.ordinary k A.double A.envelope _⟩

omit [Fintype J] in
theorem component_bound (S : Finset J) (j : ℕ) :
    0 ≤ A.component S j 0 ∧ A.component S j 0 ≤ A.time j S.card := by
  refine ⟨ENNReal.toReal_nonneg,le_trans ?_ (A.moment_bound j S).2⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (Marks.part_bound A.graph A.ordinary A.double S j)).trans_eq
      (ENNReal.toReal_ofReal (A.moment_bound j S).1)

theorem left_bound (k : ℕ) (S : Finset J) : 0 ≤ A.left k S ∧ A.left k S ≤ A.read S 1 := by
  have hi := Marks.ensemble_finite A.graph A.ordinary k
  refine ⟨Marks.integral_nonneg _ _ _ fun r _ _ => Panel.background_nonneg _ A.double S r,?_⟩
  have hu := integral_mono_ae (Marks.ensemble_integrable _ A.ordinary k
    (continuous_background A.graph A.W S)) (integrable_const (A.read S 1))
    ((Marks.ensemble_bound A.graph A.w k).mono fun r hr => background_mono _ A.double S hr.2)
  rw [integral_const,Marks.family_real _ A.ordinary,smul_eq_mul] at hu
  exact hu.trans (mul_le_of_le_one_left (Panel.background_nonneg _ A.double _ _) (A.power_bound k).2)
end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed
end
