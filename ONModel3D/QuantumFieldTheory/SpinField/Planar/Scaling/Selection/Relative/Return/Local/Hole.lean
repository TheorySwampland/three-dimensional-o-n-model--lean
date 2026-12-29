module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Hole.Norm

import Mathlib.Tactic.Linarith

/-! The terminal upper table is an exterior field test. The lower
letter cylinder and that table have disjoint private draws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local

open Critical Reference MeasureTheory Meet.Reading Finset
open Packet.Field (Model mean posterior_tree stationary_tree)
open Packet.Field.Low (value)
open Packet.Field.Hole (compressed support_clearance pull exterior_value pull_lpNorm adjoint_table)
open Packet.Field.Annulus (beyond)
open Equator.Rigid (normalizedLaw)
open Recovery.Layer.Band.Tree (extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Planar.Recovery.Strong.Magnetic (info)
open scoped Classical ENNReal RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m t n : ℕ}

theorem hole (v : Model Q Δ m A) (ht : 1 ≤ t)
    (hn : (Model.ball n).val ≤ (width m:ℝ)^(t-1)/8)
    (f : (↥(box n) → A) → ℝ) {T : Finset Site} (g : (↥T → A) → ℝ) :
    ∃ Z : Field 2 → ℝ,
      Measurable[info (beyond 0 ((width m:ℝ)^(t-1)/4))] Z ∧
      (∃ B : ℝ, ∀ ω, |Z ω| ≤ B) ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → lpNorm Z p (normalizedLaw Q).toMeasure ≤
        lpNorm ((Hilbert.tests v.q).expand T g) p v.q.toMeasure) ∧
      ⟪(Orbit.step v.fixed ^ t) ((Hilbert.tests v.q).expand (box n) f),
        (Hilbert.tests v.q).expand T g⟫ =
        ∫ ω, mean v.W n f ω * Z ω ∂(normalizedLaw Q).toMeasure := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp only [Nat.succ_sub_one] at hn ⊢
  let L := (width m:ℝ)^k
  have hn' : 2*((n:ℝ)+1) ≤ L/8 := hn
  have hL : 16 ≤ L := by linarith only [hn',Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨J,hi,hclear,_,he⟩ := compressed v.interior v.actual.margin v.omitted k
  have hj := stationary_tree v.fixed v.interior hi he
  have hc : ∀ j ∈ J.support T, L/2 ≤ ‖j‖ := support_clearance (T := T) v k hi hclear
  have hd : Disjoint (box n) (J.support T) := by
    refine disjoint_left.mpr fun j hj hh => ?_
    have hg := (hc j hh).trans (mem_box_norm.mp hj)
    linarith only [hg,hn',Nat.cast_nonneg (α := ℝ) n]
  let Z := value v.W (J.support T) (pull J g)
  obtain ⟨hm,hb⟩ := exterior_value v hL hc (pull J g)
  refine ⟨Z,hm,hb,fun p hp hp' => pull_lpNorm J g v.actual.draw hj hp hp',?_⟩
  calc
    _ = ⟪(Hilbert.tests v.q).expand T g,Orbit.step hj ((Hilbert.tests v.q).expand (box n) f)⟫ := by
      rw [posterior_tree v.fixed v.interior hi he hj,real_inner_comm]
    _ = ⟪(Hilbert.tests v.q).expand (J.support T) (pull J g),
        (Hilbert.tests v.q).expand (box n) f⟫ :=
      adjoint_table J hj g _
    _ = _ := by
      rw [real_inner_comm]
      exact Packet.Field.Plane.separated_table v.actual.draw hd f (pull J g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local
end
