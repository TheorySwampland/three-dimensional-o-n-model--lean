module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Lower.Scale

/-! Contributions to the deep part of the first stop. A thin strip
around the source axis is paid for by the ordinary correlations.
Away from that strip, use a reflection of the double charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior

open NonGaussian Bridge.Prediction Scaling.Endpoint

variable (ν : State)

/-- A reflection perpendicular to a transverse axis separates the two
sources from the double charge at y. -/
def Reflection : Prop :=
  ∀ R : ℕ, 16 ≤ R → ∀ l : ℕ, 1 ≤ l → 8*l ≤ R → ∀ y ∈ box R, l < transverse y →
    visit ν R y ≤ Real.sqrt 2 * Qualification.amplitude ν l * Threshold.axial ν (transverse y)

/-- Sites within l steps of the source axis. -/
def Strip : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 16 ≤ R → ∀ l : ℕ, 1 ≤ l → 8*l ≤ R → ∀ e : Side,
    (∑ y ∈ box R, if l < depth R e y ∧ transverse y ≤ l then
      twoPoint ν (mirror R e y - y) * visit ν R y else 0) ≤
        C * prefixMaximum ν R ^ 3 / (R : ℝ) ^ (3/2 : ℝ) * Real.sqrt ((l : ℝ) / R)

/-- The two axial factors remaining after the transverse reflection. -/
def Geometry : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 16 ≤ R → ∀ l : ℕ, 1 ≤ l → 8*l ≤ R → ∀ e : Side,
    (∑ y ∈ box R, if l < depth R e y ∧ l < transverse y then
      Threshold.axial ν (depth R e y) * Threshold.axial ν (transverse y) else 0) ≤
        C * prefixMaximum ν R ^ 2 * Real.sqrt ((R : ℝ) / l)

/-- The mirror displacement is twice the distance to the plane. -/
theorem mirror_le {ν : State} (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (e : Side) (y : Site) :
    twoPoint ν (mirror R e y - y) ≤ Threshold.axial ν (depth R e y) := by
  refine (Threshold.twoPoint_le_axial hν _ e.1).trans (Threshold.axial_antitone hν ?_)
  rw [mirror_coord, depth, Int.natAbs_mul]
  exact Nat.le_mul_of_pos_left _ (by decide)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior
end
