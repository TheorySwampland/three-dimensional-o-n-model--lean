module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Bound.Priced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Slice.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Frame

/-! A finite coefficient window controls the actual posterior and the
invariant scalar reading in the same input moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Module MvPowerSeries Finset
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Local.Control (Bound)
open Letter.Period.Mark.Slice (box_down)
open LocalTest (regular)
open Meet.Reading.Orbit.Moment (size)
open UniqueCFT.Rigidity.Arc (Jet QuotientRing read_box)
open Band.Path (amount Priced)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "D" => Fin r →₀ ℕ

private theorem second_in_box {M : ℕ} {d : D} (hd : d ∈ Jet.box (Fin r) M)
    {e : D × D} (he : e ∈ antidiagonal d) : e.2 ∈ Jet.box (Fin r) M :=
  box_down hd (le_add_self.trans_eq (mem_antidiagonal.mp he))

theorem posterior_amount (s : Setup v r) (M k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∃ l q : ℕ, 2 ≤ q ∧ ∃ C ≥ (0:ℝ),
      ∀ x : Test, amount v M k p (posterior s x) ≤ C*amount v M l q x := by
  let T := s.dynamics.T s.dynamics.potential
  let F (d : D) (x : Test) := ∑ e ∈ antidiagonal d, size v.fixed k p (T e.1 (term e.2 x)).val
  have hF (d : D) (hd : d ∈ Jet.box (Fin r) M) : Priced v M (F d) := by
    refine Priced.sum fun e he => Priced.of_piece (v := v)
      (F := fun y : regular v.fixed => size v.fixed k p (T e.1 y).val) (second_in_box hd he) ?_
    exact Letter.Period.Local.Control.posterior
      (s.dynamics.posterior s.dynamics.potential s.dynamics.initial).approaches e.1 k p hp
  change Priced v M (fun x => amount v M k p (posterior s x))
  refine (Priced.sum hF).mono fun x => ?_
  unfold amount
  refine sum_le_sum fun d _ => ?_
  rw [posterior,lift_term]
  exact Band.Path.size_sum (v := v) _ _ k hp

variable {s : Setup v r}

theorem reading_amount (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
    (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)
    (L : Dual ℝ (QuotientRing (Fin r) a.drift M)) :
    ∃ l q : ℕ, 2 ≤ q ∧ ∃ C ≥ (0:ℝ),
      ∀ x : Test, |L (a.eval M (Letter.Center.reading s.dynamics.Q x))| ≤ C*amount v M l q x := by
  let B (d : D) := L (∏ i, a.eval M (X i) ^ d i)
  let F (d : D) (x : Test) := ∑ e ∈ antidiagonal d, |term e.1 s.dynamics.Q (term e.2 x)|
  have hF (d : D) (hd : d ∈ Jet.box (Fin r) M) : Priced v M (F d) := by
    refine Priced.sum fun e he => Priced.of_piece (v := v)
      (F := fun y : regular v.fixed => |term e.1 s.dynamics.Q y|) (second_in_box hd he) ?_
    have h : Bound (fun y : regular v.fixed => ‖term e.1 s.dynamics.Q y‖) :=
      Letter.Period.Local.Control.coefficient s e.1
    simpa only [Real.norm_eq_abs] using h
  change Priced v M (fun x => |L (a.eval M (Letter.Center.reading s.dynamics.Q x))|)
  refine (Priced.sum (fun d hd => (hF d hd).smul (abs_nonneg (B d)))).mono fun x => ?_
  rw [read_box (a.eval M) (a.eval_tail M),map_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d _ => ?_)
  rw [← Algebra.smul_def,map_smul,smul_eq_mul,abs_mul,Letter.Center.reading,value_coeff]
  have he : |∑ e ∈ antidiagonal d, term e.1 s.dynamics.Q (term e.2 x)| ≤ F d x :=
    abs_sum_le_sum_abs ..
  exact (mul_comm ..).le.trans (mul_le_mul_of_nonneg_left he (abs_nonneg (B d)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
