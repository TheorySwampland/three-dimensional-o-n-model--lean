module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Individual

/-! An expense at a single sufficiently high degree pays for any specified coefficient and moment of the panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset WordJet PowerSeries Reference Real
open Profile (Panel base)
open Meet (PositiveScale window depth)
open Meet.Mixing (mean)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X}
    {ι : Type} {l : Filter ι} {a : ι → ℝ}
    {B C c L H γ : ℝ} {D : ℕ}

open Profile (degree gauge rootCost)

theorem gauge_one (V : Arm.Ordinary X) (n : ℕ) (x : X) (o : V.Ω) (i : Option V.I) :
    1 ≤ gauge V n x o i := by
  cases i with
  | none => exact le_add_of_nonneg_right (apply_nonneg _ _)
  | some i =>
    exact ((le_add_of_nonneg_right (apply_nonneg _ _)).trans
      (le_add_of_nonneg_right (apply_nonneg _ _))).trans (le_add_of_nonneg_right (apply_nonneg _ _))

def multiple (j d : ℕ) := rootCost (j+d) ^ (degree (j+d)*d)

theorem individual (V : Arm.Ordinary X) (j d : ℕ) (r : ℝ) (x : X)
    (h : ∀ i ∈ V.legs.insertNone, ∑ o ∈ V.atoms, V.q o *
      gauge V (j+d) (r^2 • x) o i ^ (degree (j+d)*(4*(j+d))) ≤ H) :
    (V.table x).Individual r j d (multiple j d * H) := by
  refine Profile.individual V (Nat.le_add_right j d) r x d ?_
  intro i hi
  refine le_trans ?_ (h i hi)
  refine sum_le_sum fun o ho => mul_le_mul_of_nonneg_left ?_ (V.right o ho)
  exact pow_le_pow_right₀ (gauge_one ..) (Nat.mul_le_mul_left _ (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
