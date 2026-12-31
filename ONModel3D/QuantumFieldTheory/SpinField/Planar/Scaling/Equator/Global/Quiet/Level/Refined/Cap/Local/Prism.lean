module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Belt.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Refinement.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Form.Region
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Locality of the finite energy on a prescribed subset of cells.
Equality of sums of two vector functionals only on that subset
suffices. No invariance is requested for the individual primitive. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local

open Finset
open UniqueCFT.Entropy.PulseWord.Algebra
open Corner.Mix (Together Admissible)
open Refined.Valuation (Cut Grid observed four four_sub)
open Refined.Parity (Bounded Tested)
open Refined.Refinement (gap_x gap_y gap_z)

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {S U A B : Finset ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Finset ι → VonNeumannAlgebra H} {x y u v Ω : H} {wide : ι → ι → Prop}
    {p : Grid ι} {f g l r : Finset ι → ℝ}

structure Prism (M : Finset ι → VonNeumannAlgebra H) (x Ω : H) (wide : ι → ι → Prop)
    (S : Finset ι) (f : Finset ι → ℝ) : Prop where
  domain : ∀ {U A B}, Cut wide (· ⊆ S) U A B → Form.Domain (M U) (M B) (M A) x Ω
  reads : ∀ {U A B}, Cut wide (· ⊆ S) U A B →
    four f U A B = Form.conditional (M U) (M B) (M A) x Ω - ‖x‖^2*(observed M Ω U A B).toReal

private theorem joined (m : Parity.Bounded M Ω) :
    join (join (M U) (M B)) (M A) = M (U ∪ A ∪ B) := by
  rw [← m.union,← m.union,union_assoc,union_comm B A,← union_assoc]

theorem prism (t : Tested M x Ω wide f) (hx : Admissible (M S) x Ω) :
    Prism M x Ω wide S f := by
  constructor
  · intro U A B c
    obtain ⟨_,hh,_⟩ := t.reads (U := U) (A := A) (B := B) ⟨trivial,c.left,c.right,c.apart⟩
    refine ⟨hx.mono t.base.vacuum.unit ((joined t.base).le.trans (t.base.mono c.valid)),?_⟩
    intro _
    rw [Read.Mix.direction_unit t.unit,← t.base.union]
    exact hh
  intro U A B c
  obtain ⟨hh,_⟩ := t.reads (U := U) (A := A) (B := B) ⟨trivial,c.left,c.right,c.apart⟩
  rw [hh,Form.conditional,Form.information,Read.Mix.direction_unit t.unit,t.unit,one_pow,
    one_mul,one_mul,joined t.base,← t.base.union,← t.base.union,Parity.changeAt,observed,observed,
    four,Parity.cost,Parity.cost,Parity.cost,Parity.cost]
  ring

variable [TopologicalSpace.SeparableSpace H]

theorem prism_sum (m : Parity.Bounded M Ω) (hd : ∀ i, ¬wide i i)
    (e : Together (M S) x y u v) (a : Prism M x Ω wide S f) (b : Prism M y Ω wide S g)
    (c : Prism M u Ω wide S l) (d : Prism M v Ω wide S r) (h : Cut wide (· ⊆ S) U A B) :
    four (f-l) U A B = four (r-g) U A B := by
  have ha : Disjoint A B := disjoint_left.mpr fun i hi hj => hd _ (h.apart _ hi _ hj)
  have ht := m.triple h.left h.right ha
  have hv := ht.sum (e.mono ((joined m).le.trans (m.mono h.valid))) m.vacuum.unit
    (a.domain h) (b.domain h) (c.domain h) (d.domain h)
  rw [four_sub,four_sub,a.reads h,b.reads h,c.reads h,d.reads h]
  linarith only [hv,congrArg (fun t => t*(observed M Ω U A B).toReal) (Form.mass e)]

theorem energy (m : Parity.Bounded M Ω) (hd : ∀ i, ¬wide i i) (hp : ∀ i j, p.separated i j → wide i j)
    (e : Together (M S) x y u v) (a : Prism M x Ω wide S f) (b : Prism M y Ω wide S g)
    (c : Prism M u Ω wide S l) (d : Prism M v Ω wide S r) (h : U ⊆ S) :
    p.energy f U + p.energy g U = p.energy l U + p.energy r U := by
  have he := p.intrinsic (gap_x p hp) (gap_y p hp) (gap_z p hp) (ok := (· ⊆ S))
    (fun hs ht => ht.trans hs) (fun _ _ _ => prism_sum m hd e a b c d) h
  simp only [Grid.energy,Grid.sub,Pi.sub_apply] at he ⊢
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local
