module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Belt.Paid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-! Exact support of the two readings on the same finite table.
The enlarged sides are the outer disk and the inner complement,
respectively. The common window term lies entirely in the belt. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local

open Finset
open UniqueCFT.Entropy.PulseWord.Algebra
open Refined.Valuation (Grid four four_sub)
open Refined.Parity (Tested Far Within single)
open Belt (Nested)

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {I S O : Finset ι}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Finset ι → VonNeumannAlgebra H} {x Ω : H} {wide : ι → ι → Prop}
    {p : Grid ι} {f : Finset ι → ℝ}

theorem strips (h : Nested M I S O) :
    (S \ I) ∪ (O \ S) = O \ I := by
  ext i
  have h₁ : i ∈ I → i ∈ S := fun hi => h.lower hi
  have h₂ : i ∈ S → i ∈ O := fun hi => h.upper hi
  simp only [mem_union,mem_sdiff]
  tauto

theorem readings [TopologicalSpace.SeparableSpace H] (h : Nested M I S O)
    (t : Tested M x Ω wide f) (hi : Far wide p I Sᶜ) (ho : Far wide p Oᶜ (S \ I))
    (hf : Within M x Ω S) :
    single M x Ω p f S = side M (S \ I) (O \ S) (M I) (M S) (M O) p x Ω f ∧
      other (M S) x Ω (single M x Ω p f S) =
        side M (S \ I) (O \ S) (M O).commutant (M S).commutant (M I).commutant p x Ω f := by
  obtain ⟨hx,hΩ⟩ := h.paid t hi ho hf
  have hs := h.sum t hi ho hx hΩ
  have hy := exact_rail t.base h.hull_out h.outer_out
  have hz := exact_rail t.base h.hull_out h.belt_out
  have hp := t.base.mono h.lower
  have hq := t.base.mono h.upper
  have h₁ := rail_eq (Ω := Ω) t.unit h.inner hy hz
  have h₂ := rail_eq (Ω := Ω) t.unit (opposite hy) (opposite h.inner) (opposite hz)
  rw [reversed hp hq t.unit,reversed hp hq t.base.vacuum.unit] at h₂
  dsimp only at hs
  rw [four_sub] at hs
  have ha : four (Parity.cost M x Ω) ∅ (S \ I) (O \ S) =
      Corner.Mix.reading (M (S \ I)) x Ω + Corner.Mix.reading (M (O \ S)) x Ω -
      Corner.Mix.reading (M ∅) x Ω - Corner.Mix.reading (M (O \ I)) x Ω := by
    simp only [four,empty_union,strips h,Parity.cost]
  rw [ha,other,Belt.anchor] at hs
  rw [side,side,other]
  constructor <;> linarith only [hs,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local
