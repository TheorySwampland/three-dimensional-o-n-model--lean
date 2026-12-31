module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Prism
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Section.Paid
import Mathlib.Tactic.Ring

/-! A primitive restricted to one belt. No conditional
measurement on a region extending beyond the belt is used. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap

open Finset
open scoped ENNReal
open Refined.Valuation (Cut Grid observed four)
open Refined.Parity (Represents Tested)
open Corner.Mix (Admissible)

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {S U A B : Finset ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Finset ι → VonNeumannAlgebra H} {x Ω : H} {wide test : ι → ι → Prop}
    {p : Grid ι} {f g : Finset ι → ℝ}

structure Restricted (M : Finset ι → VonNeumannAlgebra H) (x Ω : H) (wide : ι → ι → Prop)
    (S : Finset ι) (f : Finset ι → ℝ) : Prop where
  base : Parity.Bounded M Ω
  unit : ‖x‖ = 1
  reads : ∀ {U A B}, Cut wide (· ⊆ S) U A B →
    Represents M x Ω f U A B ∧ observed M x U A B ≠ ⊤ ∧ observed M Ω U A B ≠ ⊤

namespace Restricted

open scoped ENNReal
open UniqueCFT.Entropy.PulseWord.Algebra (join)

theorem of_tested (h : Tested M x Ω wide f) (S : Finset ι) : Restricted M x Ω wide S f :=
  ⟨h.base,h.unit,fun c => h.reads ⟨trivial,c.left,c.right,c.apart⟩⟩

theorem exists_of_finite [TopologicalSpace.SeparableSpace H] (m : Parity.Bounded M Ω)
    (d : Valuation.Separation test wide) (hx : ‖x‖ = 1)
    (u : Valuation.Finite test (· ⊆ S) M x) (v : Valuation.Finite test (· ⊆ S) M Ω) :
    ∃ f, Restricted M x Ω wide S f := by
  obtain ⟨f,hf⟩ := m.toPartition.primitive d hx m.vacuum.unit u v
  exact ⟨f,m,hx,fun c => ⟨hf _ _ _ c,u.groups m.toPartition d hx (c.mono d),
    v.groups m.toPartition d m.vacuum.unit (c.mono d)⟩⟩

theorem prism (t : Restricted M x Ω wide S f) (hx : Admissible (M S) x Ω) :
    Local.Prism M x Ω wide S f := by
  have he (U A B : Finset ι) : join (join (M U) (M B)) (M A) = M (U ∪ A ∪ B) := by
    rw [← t.base.union,← t.base.union,union_assoc,union_comm B A,← union_assoc]
  constructor
  · intro U A B c
    refine ⟨hx.mono t.base.vacuum.unit ((he U A B).le.trans (t.base.mono c.valid)),?_⟩
    intro _
    rw [Read.Mix.direction_unit t.unit,← t.base.union]
    exact (t.reads c).2.1
  intro U A B c
  rw [(t.reads c).1,Form.conditional,Form.information,Read.Mix.direction_unit t.unit,t.unit,one_pow,
    one_mul,one_mul,he,← t.base.union,← t.base.union,Parity.changeAt,observed,observed]
  simp only [four,Parity.cost]
  ring

theorem agree (t : Restricted M x Ω wide S f) (u : Restricted M x Ω wide S g)
    (hp : ∀ i j, p.separated i j → wide i j) (hs : U ⊆ S) :
    p.energy f U = p.energy g U :=
  p.intrinsic (Refinement.gap_x p hp) (Refinement.gap_y p hp) (Refinement.gap_z p hp)
    (ok := (· ⊆ S)) (fun h k => k.trans h)
    (fun _ _ _ c => by rw [(t.reads c).1,(u.reads c).1]) hs

end Restricted
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap
