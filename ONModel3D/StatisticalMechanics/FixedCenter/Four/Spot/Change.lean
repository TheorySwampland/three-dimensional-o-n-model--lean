module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Projection

/-! In the rotated coordinates the move increases one squared radius affinely and fixes all other positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot

open Finset MeasureTheory PhaseDiagram LeeYang
open Four.Stream
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ C R b s h δ y θ : ℝ}
variable (G : Graph N V E)

variable [DecidableEq V] [DecidableEq E]

open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Rotation (turn)

theorem level_move (h : Allow C δ) (θ : ℝ) (neg : Bool) (j : Site V E) (q : Base N V E) :
    level G C j (turn G θ (move G C δ θ neg j q)) ^ 2 =
      (1-δ) * level G C j (turn G θ q) ^ 2 + δ := by
  cases j with
  | inl i =>
    simp only [level,scale,value,Sum.elim_inl,div_one,Graph.A,ite_true,turn_spin,
      at_spin,Push.rotate_bump,Push.sq_first G.axes h.pos h.half]
  | inr e =>
    let U := fun x : Base N V E => fun p => (turn G θ x).2 (e,p)
    have he : U (move G C δ θ neg (.inr e) q) = Disc.bump C δ neg (U q) := by
      unfold U
      rw [turn_center,at_center,Disc.rotate_lift,turn_center]
    change (‖U (move G C δ θ neg (.inr e) q) true‖/C)^2 =
      (1-δ)*(‖U q true‖/C)^2 + δ
    rw [he,div_pow,Disc.sq_true C h.pos h.half]
    have hC : 0 < C := zero_lt_one.trans_le h.one
    field_simp

theorem unchanged {j l : Site V E} (hl : l ≠ j) (q : Base N V E) (C δ θ : ℝ) (neg p : Bool) :
    value G l (move G C δ θ neg j q) p = value G l q p := by
  cases j <;> cases l <;>
    simp_all only [ne_eq,Sum.inl.injEq,Sum.inr.injEq,value,Sum.elim_inl,Sum.elim_inr,
      move,Prod.map_fst,Prod.map_snd,row,single,Graph.A,ite_false,id_eq]

omit [DecidableEq V] [DecidableEq E] in
theorem turned (q : Base N V E) (j : Site V E) (θ : ℝ) :
    value G j (turn G θ q) true =
      (Real.cos θ:ℂ) * value G j q true - (Real.sin θ:ℂ) * value G j q false := by
  cases j with
  | inl i => exact Push.rotate_first G.axes θ (q.1 i)
  | inr e => rfl

theorem turned_other {j l : Site V E} (hl : l ≠ j) (q : Base N V E) (C δ θ : ℝ) (neg : Bool) :
    value G l (turn G θ (move G C δ θ neg j q)) true = value G l (turn G θ q) true := by
  rw [turned,turned,unchanged G hl,unchanged G hl]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot
end
