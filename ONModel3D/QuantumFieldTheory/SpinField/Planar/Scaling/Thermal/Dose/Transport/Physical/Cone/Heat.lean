module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Genuine

/-! Heat keeps the nonnegative vectors of the physical space. One step of the
lattice transfer is a translation followed by a conditional expectation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar (positive)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light
open Ultra (sections vector operator act operator_vector)
open Plane (Whole family Hilbert nested_le toWhole toWhole_heat toWhole_origin time origin forward forward_apply step step_norm
  timeTranslate timeTranslate_ae wholePower count)
open MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

theorem forward_positive {x : Whole ν} (hx : x.val ∈ positive ν.toMeasure) :
    (forward hν x).val ∈ positive ν.toMeasure := by
  refine whole_dual fun y hy => ?_
  rw [forward_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  refine inner_positive hy ?_
  have hp := Thermal.Bond.shift_preserves hν (Pi.single 0 1)
  filter_upwards [timeTranslate_ae hν 1 x.val, hp.quasiMeasurePreserving.ae hx] with z h₁ h₂
  rw [h₁]
  exact h₂

theorem power_positive (n : ℕ) {x : Whole ν} (hx : x.val ∈ positive ν.toMeasure) :
    ((step hν ^ n) x).val ∈ positive ν.toMeasure := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [pow_succ']
    exact forward_positive hν (forward_positive hν ih)

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
  {t : ℕ → ℝ} (ht : Tendsto t U atTop)

/-- The physical vectors represented by nonnegative functions of the lattice plane. -/
@[expose] def upper : Set (Hilbert hν (nested_le U hW) ht) := toWhole hν hW ht ⁻¹' cone ν U

theorem upper_closed : IsClosed (upper hν hW ht) :=
  (cone_closed U).preimage (toWhole hν hW ht).continuous

theorem upper_zero : (0 : Hilbert hν (nested_le U hW) ht) ∈ upper hν hW ht := fun ξ _ => by
  rw [map_zero, inner_zero_right]
  exact ⟨le_rfl, rfl⟩

theorem upper_add {x y : Hilbert hν (nested_le U hW) ht} (hx : x ∈ upper hν hW ht) (hy : y ∈ upper hν hW ht) :
    x + y ∈ upper hν hW ht := fun ξ hξ => by
  rw [map_add, inner_add_right, Complex.add_re, Complex.add_im]
  exact ⟨add_nonneg (hx ξ hξ).1 (hy ξ hξ).1, by rw [(hx ξ hξ).2, (hy ξ hξ).2, add_zero]⟩

theorem upper_smul {c : ℝ} (hc : 0 ≤ c) {x : Hilbert hν (nested_le U hW) ht} (hx : x ∈ upper hν hW ht) :
    (c : ℂ) • x ∈ upper hν hW ht := fun ξ hξ => by
  rw [map_smul, inner_smul_right, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  exact ⟨mul_nonneg hc (hx ξ hξ).1, by rw [(hx ξ hξ).2, mul_zero]⟩

theorem upper_origin : origin hν (nested_le U hW) ht ∈ upper hν hW ht := by
  change toWhole hν hW ht _ ∈ cone ν U
  rw [toWhole_origin]
  refine Upper.mem fun i => ?_
  filter_upwards [UniqueCFT.Entropy.Planar.vacuum_ae Recovery.Plane.face ν.toMeasure] with z hz
  change 0 ≤ ((UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face ν.toMeasure).val z).re ∧
    ((UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face ν.toMeasure).val z).im = 0
  rw [hz]
  exact ⟨zero_le_one, rfl⟩

theorem upper_pair (hu : (U : Filter ℕ) ≤ atTop) {x y : Hilbert hν (nested_le U hW) ht}
    (hx : x ∈ upper hν hW ht) (hy : y ∈ upper hν hW ht) : 0 ≤ (⟪x, y⟫_ℂ).re ∧ (⟪x, y⟫_ℂ).im = 0 := by
  rw [← (toWhole hν hW ht).inner_map_map]
  exact cone_pair hu hx hy

/-- Heat keeps the cone. -/
theorem upper_heat (hu : (U : Filter ℕ) ≤ atTop) {s : ℝ} (hs : 0 < s) {x : Hilbert hν (nested_le U hW) ht}
    (hx : x ∈ upper hν hW ht) :
    time hν (nested_le U hW) ht ((s : ℂ) * Complex.I) x ∈ upper hν hW ht := by
  obtain ⟨ξ, hξ, he⟩ := cone_section hu hx
  change toWhole hν hW ht _ ∈ cone ν U
  rw [toWhole_heat hν hW ht hs, ← he, operator_vector]
  exact Upper.mem fun i => power_positive hν (count t s i) (hξ i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
