module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Beyond
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One motion of the exterior tables gives the whole elimination: the
middle wall estimate, the radial state of every wall input, and the
decay of each marked step on the actual lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap

open Critical Filter MeasureTheory NonGaussian
open Equator.Rigid (Measured)
open Equator.Law (dimension)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {L M : ℝ}

/-- The radius is chosen after the distance of the exterior tables. -/
theorem returns (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (hJ : Exhausts hν hS Q)
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hT : ∀ᶠ ρ : ℝ in atTop, ∀ R : Spacing, Travels hν S p Q R L M ρ) :
    ∃ (R : Spacing) (C : ℝ), R.val < 1 ∧ 0 ≤ C ∧ Returns hν S p Q R (2/R.val) C := by
  obtain ⟨C,hC,hb⟩ := beyond hν hS hL hM
  obtain ⟨ρ,hρ,ht⟩ := (hb.and hT).exists
  obtain ⟨D,hD⟩ := exists_nat_gt (max 1 (ρ/256))
  have hD₁ : (1:ℝ) < D := (le_max_left ..).trans_lt hD
  have hD₂ : ρ < 256*(D:ℝ) := by
    have := (le_max_right ..).trans_lt hD
    rwa [div_lt_iff₀ (by norm_num),mul_comm] at this
  have hpos : 0 < (D:ℝ) := zero_lt_one.trans hD₁
  let R : Spacing := ⟨1/(100000*(D:ℝ)),div_pos one_pos (mul_pos (by norm_num) hpos)⟩
  have he : (D:ℝ)*R.val = 1/100000 := by
    change (D:ℝ)*(1/(100000*(D:ℝ))) = _
    field_simp
  have hR : R.val < 1/4096 := by
    have : R.val ≤ (D:ℝ)*R.val := le_mul_of_one_le_left R.property.le hD₁.le
    linarith only [this,he]
  have hm := Signal.middle hν hS hp (D := D) (by exact_mod_cast hD₁.le) hD₂
    (by rw [mul_assoc (64:ℝ),he]; norm_num) hC (hρ hp hw hQ (ht R))
  exact ⟨R,2*C,hR.trans (by norm_num),by positivity,
    Origin.returns hν hS hp hw hQ hR (by positivity) hJ hm⟩

theorem physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (hJ : Exhausts hν hS Q)
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hT : ∀ᶠ ρ : ℝ in atTop, ∀ R : Spacing, Travels hν S p Q R L M ρ) :
    let Δ := dimension p Q
    let W := low Q Δ 21
    letI : FiniteDimensional ℝ W :=
      (Letter.Packet.Field.Radial.of_measured hν hS hp hw hQ).finite 21
    ∃ (R : Spacing) (C : ℝ), 0 ≤ C ∧ Works hν S p (stdOrthonormalBasis ℝ W) R C := by
  obtain ⟨R,C,hR,hC,h⟩ := returns hν hS hp hw hQ hJ hL hM hT
  exact ⟨R,C,hC,Eliminate.physical hν hS hp hw hQ hR (div_pos two_pos R.property) hC h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap
end
