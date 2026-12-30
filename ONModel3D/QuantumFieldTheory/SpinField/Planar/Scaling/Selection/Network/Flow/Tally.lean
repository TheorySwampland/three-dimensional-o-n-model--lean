module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Insert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Sums over the length of a chain with the powers of one factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open scoped Topology

namespace Frame

variable {κ : Type*} (F : Frame κ) {o : F.Tables} {P : Type*} [MeasurableSpace P]

open scoped Classical in
/-- The powers of a factor beginning with the zeroth one, compensated by the
powers of the ratio. The given sequence begins with the first power. -/
def geometric (S : F.Quantity o ℕ) (hS : S.weight = Weight.one) : F.Quantity o ℕ :=
  Symbol.sum (fun k : Bool => cond k
      (Symbol.constant (fun n : ℕ => if n = 0 then 1 else 0) .of_discrete (K := 1) fun n => by
        split_ifs
        · exact norm_one.le
        · exact norm_zero.trans_le zero_le_one)
      ((S.pull (fun n => n-1) .of_discrete).times
        (Symbol.constant (fun n : ℕ => if n = 0 then 0 else F.ratio.val⁻¹) .of_discrete
          (K := F.ratio.val⁻¹) fun n => by
            have h : 0 < F.ratio.val := F.ratio.property
            split_ifs
            · exact norm_zero.trans_le (inv_nonneg.mpr h.le)
            · exact (Real.norm_of_nonneg (inv_nonneg.mpr h.le)).le) (Symbol.pull_one hS _ _) rfl))
    Weight.one fun k => by cases k <;> rfl

/-- The compensation of the chain length. -/
def puff (n : ℕ) : ℝ := 2^n * F.ratio.val^n

theorem measurable_puff : Measurable fun p : P × ℕ => F.puff p.2 :=
  (measurable_from_nat (f := F.puff)).comp measurable_snd

/-- Sum a quantity over the length of a chain, with the powers of a factor. -/
def tally (S : F.Quantity o (P × ℕ)) (c : Weight P) (G : F.Quantity o ℕ)
    (hG : G.weight = Weight.one) : F.Quantity o P :=
  Symbol.integral (Measure.count : Measure ℕ)
    ((F.scale S (c.pull Prod.fst measurable_fst) (fun p => F.puff p.2) F.measurable_puff).weigh
      (G.pull Prod.snd measurable_snd) (Symbol.pull_one hG _ _)) c rfl (fun p => (1/2)^p.2)
    ((measurable_from_nat (f := fun j : ℕ => ((1/2:ℝ))^j)).comp measurable_snd) zero_le_two
    (fun _ => half_integrable) fun _ => half_integral

/-- Apply a finite matrix of quantities. -/
def act {ι ρ ν : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Countable ν]
    [MeasurableSpace ρ] [DiscreteMeasurableSpace ρ] [Countable ρ] [MeasurableSpace ν]
    [DiscreteMeasurableSpace ν] (M : F.Quantity o (ρ × ι)) (hM : M.weight = Weight.one)
    (x : F.Quantity o (ι × ν)) (hx : x.weight = Weight.one) : F.Quantity o (ρ × ν) :=
  Symbol.sum (fun i : ι => (M.pull (fun q : ρ × ν => (q.1,i)) .of_discrete).times
    (x.pull (fun q => (i,q.2)) .of_discrete) (Symbol.pull_one hM _ _) (Symbol.pull_one hx _ _))
    Weight.one fun _ => rfl

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
