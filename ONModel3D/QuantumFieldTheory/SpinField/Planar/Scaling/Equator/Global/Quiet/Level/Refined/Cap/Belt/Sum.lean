module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Belt.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-! The actual symmetric reading on a finite mesh is a sum of
three ordinary information differences, the two disk costs and a
four-term expression supported in the belt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Belt

open Finset
open UniqueCFT.Entropy.PulseWord.Algebra (FiniteInfo mutualInfo)
open Refined.Valuation (Grid four)
open Refined.Parity (changeAt single Tested Far)

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {I S O : Finset ι}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Finset ι → VonNeumannAlgebra H} {x Ω : H} {wide : ι → ι → Prop}
    {p : Grid ι} {f : Finset ι → ℝ}

def gaps (x : H) (I S O : VonNeumannAlgebra H) :=
  mutualInfo x I S.commutant + mutualInfo x S O.commutant - mutualInfo x I O.commutant

def anchor (x Ω : H) (I S O : VonNeumannAlgebra H) :=
  gaps x I S O - gaps Ω I S O + Corner.Mix.reading S x Ω + Corner.Mix.reading S.commutant x Ω

structure Paid (x : H) (I S O : VonNeumannAlgebra H) : Prop where
  left : FiniteInfo x I S.commutant
  right : FiniteInfo x S O.commutant

theorem Nested.sum [TopologicalSpace.SeparableSpace H]
    (h : Nested M I S O) (t : Tested M x Ω wide f)
    (hi : Far wide p I Sᶜ) (ho : Far wide p Oᶜ (S \ I))
    (hx : Paid x (M I) (M S) (M O)) (hv : Paid Ω (M I) (M S) (M O)) :
    let v := single M x Ω p f S
    v + other (M S) x Ω v =
      anchor x Ω (M I) (M S) (M O) + four (p.energy f - Parity.cost M x Ω) ∅ (S \ I) (O \ S) := by
  have h₁ := h.eliminate t.base t.unit hx.left hx.right
  have h₂ := h.eliminate t.base t.base.vacuum.unit hv.left hv.right
  have hx' : S \ (S \ I) = I := Finset.sdiff_sdiff_eq_self h.lower
  have hy' : Sᶜ \ (O \ S) = Oᶜ := by
    ext i
    have he : i ∈ S → i ∈ O := fun hi => h.upper hi
    simp only [mem_sdiff,mem_compl]
    tauto
  have hy : O \ S ⊆ Sᶜ := fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2
  have h₃ := separated t (X := S \ I) sdiff_subset hy (p := p)
    (by rw [hx']; exact hi) (by rw [hy']; exact ho)
  rw [hx',hy'] at h₃
  dsimp only at h₃ ⊢
  rw [h₃,anchor,gaps,gaps,rim,Parity.cost,Pi.sub_apply,changeAt,changeAt]
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Belt
end
