module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Measurement

/-! Polynomial count for the fourth moment of one physical grid. The
bound retains four copies of the Taylor power of the physical radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

namespace Gain
open Fixed.Construction.Mesh.Grid (dimension noiseMoment)

def windowPrice (c B : ℝ) :=
  (mixedCost c B ^ 2 * (5:ℝ)^6)^2 * 3 * (1 + momentCost c B 24 + noiseMoment^2)

def rootPrice (k : ℕ) (c B L : ℝ) :=
  16 * ((6:ℝ)^3)^4 * L^4 * windowPrice c B * Grid.Net.capacity k ^ 26

variable {k : ℕ} {c B M N L : ℝ}

theorem windowPrice_nonneg (hc : 0 < c) (hB : 1 ≤ B) : 0 ≤ windowPrice c B := by
  have := momentCost_pos hc hB 24
  unfold windowPrice
  positivity

theorem rootPrice_nonneg (k : ℕ) (hc : 0 < c) (hB : 1 ≤ B) (L : ℝ) :
    0 ≤ rootPrice k c B L := by
  have := windowPrice_nonneg hc hB
  unfold rootPrice
  positivity

theorem windowCost_le (hN : 1 ≤ N) (c B : ℝ) :
    windowCost c B N ≤ windowPrice c B * N^14 := by
  unfold windowCost
  rw [mul_pow N noiseMoment]
  calc
    _ ≤ (mixedCost c B ^ 2 * (5*N)^6)^2 * 3 *
        (N^2 + N^2 * momentCost c B 24 + N^2 * noiseMoment^2) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (one_le_pow₀ hN) le_rfl) le_rfl)
        (by positivity)
    _ = _ := by unfold windowPrice; ring

theorem physical_cost (hk : 1 ≤ (k:ℝ)) (hc : 0 < c) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (L t : ℝ) :
    16 * layerFourth c B M (L*t) (dimension (Grid.Net.Index k M)) ≤
      rootPrice k c B L * t^4 * M^90 := by
  let d := dimension (Grid.Net.Index k M)
  have hd : 1 ≤ d := Grid.one_le_dimension _
  have ha : 0 ≤ d := zero_le_one.trans hd
  have hb : d ≤ Grid.Net.capacity k * M^3 := Grid.Net.channels hk hM
  have hw := windowPrice_nonneg hc hB
  unfold layerFourth
  calc
    _ ≤ 16 * ((d^3)^4 * (((6:ℝ)^3)^4 * ((L*t * M^3)^4 * (windowPrice c B * d^14)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (windowCost_le hd _ _)
          (by positivity)) (by positivity)) (by positivity)) (by positivity)
    _ = (16 * ((6:ℝ)^3)^4 * L^4 * windowPrice c B * t^4 * M^12) * d^26 := by ring
    _ ≤ (16 * ((6:ℝ)^3)^4 * L^4 * windowPrice c B * t^4 * M^12) *
        (Grid.Net.capacity k * M^3)^26 := by gcongr
    _ = _ := by unfold rootPrice; ring

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
