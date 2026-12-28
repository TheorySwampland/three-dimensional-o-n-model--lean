module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Sensor
public import UniqueCFT.Lattice.Report.Bayes

/-! Finite histories of disjoint terminal blocks. The initial record
may retain every private letter in its own block. Bayes' rule for one
block determines the law of that history at a fixed terminal word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band

open MeasureTheory ProbabilityTheory
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root
open Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2

structure Tree (A H : Type) [Fintype A] [Fintype H] (c : Site) (L : ℕ) where
  history : Sensor H c L
  update : Site → H → Law A

namespace Tree

variable {A H : Type} [Fintype A] [Fintype H] {c : Site} {L n : ℕ}
    (P : Tree A H c L)

def output : Sensor A c L where
  read σ i := (P.history.read σ i).bind (P.update i)
  measurable i a := Finset.measurable_sum _ fun h _ =>
    (P.history.measurable i h).mul measurable_const
  support i a := by
    intro σ τ he
    have hh : P.history.read σ i = P.history.read τ i := by
      ext h
      exact P.history.support i h he
    simp only [hh]

/-- Off the observed box no conditioning is performed. -/
def reverse (y : Word A n) : Sensor H c L where
  read σ i := if hi : i ∈ box n then
    (P.history.read σ i).posterior (P.update i) (y ⟨i,hi⟩)
    else P.history.read σ i
  measurable i h := by
    by_cases hi : i ∈ box n
    · simp only [dite_eq_left hi,Law.posterior_mass]
      exact ((P.history.measurable i h).mul measurable_const).div
        (P.output.measurable i (y ⟨i,hi⟩))
    · simp only [dite_eq_right hi]
      exact P.history.measurable i h
  support i h := by
    intro σ τ he
    have hh : P.history.read σ i = P.history.read τ i := by
      ext a
      exact P.history.support i a he
    simp only [hh]

def step (h : Word H n) : Law (Word A n) :=
  Law.array fun i => P.update i.val (h i)

/-- The joint weight in forward order, before the observations
are fixed, is the same as the weight in reverse sampling order. -/
theorem reverse_mass (σ : Ω) (y : Word A n) (h : Word H n) :
    P.output.weight y σ * (P.reverse y).weight h σ =
      P.history.weight h σ * (P.step h).mass y := by
  simp only [Sensor.weight,Sensor.array,Law.array,step,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [reverse,dite_eq_left i.property,Law.posterior_mass,output]
  exact mul_div_cancel₀ _ (((P.history.read σ i.val).bind (P.update i.val)).positive _).ne'

theorem step_independent (σ : Ω) (n : ℕ) :
    (P.history.array n σ).bind P.step = P.output.array n σ :=
  Law.array_bind (fun i : ↥(box n) => P.history.read σ i.val)
    (fun i => P.update i.val)

end Tree

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band
end
