module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Lift
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc.Direction
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Push.Coordinate

/-! Each of the two moves has the same raised radius after rotation. One sign controls the old first-plane amplitude as well. -/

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

theorem at_spin (i : V) (q : Base N V E) (C δ θ : ℝ) (neg : Bool) :
    (move G C δ θ neg (.inl i) q).1 i = Push.undo G.axes θ δ neg (q.1 i) := by
  simp [move,single]

theorem at_center (e : E) (q : Base N V E) (C δ θ : ℝ) (neg : Bool) :
    (fun p => (move G C δ θ neg (.inr e) q).2 (e,p)) =
      Disc.lift C δ θ neg (fun p => q.2 (e,p)) := by
  funext p
  simp [move,row,single]

theorem old_sign (j : Site V E) (q : Base N V E) (h : Allow C δ) (θ : ℝ) :
    ∃ neg, Real.sqrt (1-δ)*‖value G j q true‖ ≤
      ‖value G j (move G C δ θ neg j q) true‖ := by
  cases j with
  | inl i =>
    obtain ⟨u,hu⟩ := Push.undo_exists G.axes h.pos h.half θ (q.1 i)
    use u
    change _ ≤ ‖coord G.a G.b ((move G C δ θ u (.inl i) q).1 i)‖
    rw [at_spin]
    exact hu
  | inr e =>
    obtain ⟨u,hu⟩ := Disc.good_sign C h.pos h.half θ (fun p => q.2 (e,p))
    use u
    change _ ≤ ‖(move G C δ θ u (.inr e) q).2 (e,true)‖
    rw [show _ = _ from congrFun (at_center G e q C δ θ u) true]
    exact hu

omit [DecidableEq V] [DecidableEq E] in
theorem turn_center (e : E) (q : Base N V E) (θ : ℝ) :
    (fun p => (Rotation.turn G θ q).2 (e,p)) = Disc.rotate θ (fun p => q.2 (e,p)) := rfl

omit [DecidableEq V] [DecidableEq E] in
theorem turn_spin (i : V) (q : Base N V E) (θ : ℝ) :
    (Rotation.turn G θ q).1 i = Push.rotate G.axes θ (q.1 i) := rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot
end
