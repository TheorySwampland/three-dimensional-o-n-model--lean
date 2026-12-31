module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Parity.Spaced
import Mathlib.Tactic.Ring

/-! On the two sides of a narrow belt the sum of the readings
splits into two measured separated changes, a fixed exterior
normalization and a single projected four-term expression in the belt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Belt

open Finset
open Refined.Valuation (Grid four edge edge_sub four_sub corrected)
open Refined.Parity (cost changeAt outerInfo single Tested Far)
open Corner.Mix (reading)

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {S X Y : Finset ι}
    {p : Grid ι} {f : Finset ι → ℝ}

theorem split (f : Finset ι → ℝ) (hx : X ⊆ S) (hy : Y ⊆ Sᶜ) :
    edge f S = four f X (S \ X) Sᶜ + four f Y (Sᶜ \ Y) X + four f ∅ X Y := by
  rw [Refined.Valuation.edge_eq]
  simp only [four,union_sdiff_of_subset hx,union_sdiff_of_subset hy,union_compl,empty_union]
  rw [union_comm Y X,union_comm Sᶜ X]
  ring

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Finset ι → VonNeumannAlgebra H} {x Ω : H} {wide : ι → ι → Prop}

def rim (M : Finset ι → VonNeumannAlgebra H) (x Ω : H) (S : Finset ι) :=
  (outerInfo M x - outerInfo M Ω) S + Parity.cost M x Ω S + Corner.Mix.reading (M S).commutant x Ω

theorem separated (h : Tested M x Ω wide f) (hx : X ⊆ S) (hy : Y ⊆ Sᶜ)
    (hi : Far wide p (S \ X) Sᶜ) (ho : Far wide p (Sᶜ \ Y) X) :
    let v := single M x Ω p f S
    v + other (M S) x Ω v =
      rim M x Ω S + changeAt M x Ω X (S \ X) Sᶜ + changeAt M x Ω Y (Sᶜ \ Y) X +
        four (p.energy f - Parity.cost M x Ω) ∅ X Y := by
  have d : Disjoint X Sᶜ := (disjoint_compl_right (a := S)).mono_left hx
  have h₁ := (h.reads (U := X) (A := S \ X) (B := Sᶜ)
    ⟨trivial,disjoint_left.mpr (fun _ hx hi => (mem_sdiff.mp hi).2 hx),d,
      fun i hi' j hj => (hi i hi' j hj).1⟩).1.project (p := p)
        (fun i hi' j hj => (hi i hi' j hj).2)
  have h₂ := (h.reads (U := Y) (A := Sᶜ \ Y) (B := X)
    ⟨trivial,disjoint_left.mpr (fun _ hy hi => (mem_sdiff.mp hi).2 hy),d.symm.mono_left hy,
      fun i hi' j hj => (ho i hi' j hj).1⟩).1.project (p := p)
        (fun i hi' j hj => (ho i hi' j hj).2)
  dsimp only [single,corrected,other,rim]
  rw [split _ hx hy,h₁,h₂]
  unfold Parity.cost
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Belt
end
