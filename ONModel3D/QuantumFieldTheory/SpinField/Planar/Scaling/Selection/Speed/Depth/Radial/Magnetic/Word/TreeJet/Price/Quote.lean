module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Price.Setting
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Mark.Error
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fix a growth bound for open terms. It may depend on the degree because it pays only for absolute errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {κ : Type} [Fintype κ] {b : Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {D A₀ C₀ q r H M M₀ δ K : ℝ}
    {a : Arm.Rate}

namespace Setting
variable (u : Setting ν b D A₀ C₀ q a)

def cap := Entry.limit D u.l

def surcharge := Physical.surcharge κ C₀ u.M₀

theorem surcharge_nonneg : 0 ≤ u.surcharge := by
  have hc := u.fixed
  have hf := u.forward.1
  have hp := Physical.span_nonneg κ
  unfold surcharge Physical.surcharge
  positivity

theorem first : 1 ≤ u.M := u.forward.1.trans u.tuning.level

theorem ceiling : u.M ≤ u.M' :=
  (le_mul_of_one_le_right (zero_le_one.trans u.first)
    (Scalar.entrance_ge κ u.first)).trans u.block

theorem final : u.M ≤ u.G :=
  u.ceiling.trans ((le_mul_of_one_le_left (zero_le_one.trans u.reserve.fixed)
    (le_add_of_nonneg_right u.reserve.room.le)).trans u.reserve.first)

theorem bound : 1+u.γ ≤ u.G := by
  linarith only [u.final,u.tuning.gate,u.tuning.narrow.2]

theorem transport : Forward ν u.M := u.forward.mono u.tuning.level

def rowFee (V : ℝ) := u.H*V^(u.l+1)

def coefficient (V : ℝ) := max u.M (Fintype.card κ*(V*u.rowFee V))

def growth (V : ℝ) :=
  max (max 1 (6*D)) (max (Cut.Wall.fee κ u.H * V) (3+Fintype.card κ*(u.coefficient V)^2))

variable (V : ℝ)

theorem growth_one : 1 ≤ u.growth V := (le_max_left ..).trans (le_max_left ..)

theorem growth_leaf : 6*D ≤ u.growth V := (le_max_right ..).trans (le_max_left ..)

theorem growth_fee : Cut.Wall.fee κ u.H * V ≤ u.growth V :=
  (le_max_left ..).trans (le_max_right ..)

theorem growth_step : 3+Fintype.card κ*(u.coefficient V)^2 ≤ u.growth V :=
  (le_max_right ..).trans (le_max_right ..)

theorem rowFee_nonneg (hv : 1 ≤ V) : 0 ≤ u.rowFee V :=
  mul_nonneg (zero_le_one.trans u.tuning.weight) (pow_nonneg (zero_le_one.trans hv) _)

def InRange (k m : ℕ) (η R : ℝ) :=
  Mark.Error κ k m η u.H u.cap (u.rowFee V) V (u.growth V) u.β u.M u.surcharge u.Z R

theorem price_error (k : ℕ) :
    ∃ R : ℝ, ∀ (F : Flow.Frame κ) (t : F.Tone) (c : ℝ) (j : ℕ),
      u.InRange V k (full u.l (Contact.form t)) (Real.exp (-c*j)) (loss R c (F.size t) j) :=
  Mark.error u.l k u.H u.cap (u.rowFee V) V u.β u.M u.surcharge u.Z (u.growth_one V)

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
