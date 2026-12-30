module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Cone.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Operator.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Diagonal

/-! Nonnegative vectors of the finite samples. A physical vector realized by
nonnegative vectors of the samples belongs to the cone of the plane. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar (positive)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane (Bit)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge (Row hit)
open Ultra (sections vector operator act operator_vector inner_vector)
open Plane (Whole family Hilbert nested nested_le toWhole embed embed_toWhole embed_vector realize restrict push push_apply
  atom atom_ae sampleAtom selected align frame frame_apply frame_coeff direction)
open MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open scoped InnerProductSpace Topology ComplexOrder

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- Every coordinate of the section is nonnegative. -/
@[expose] def Low (η : sections Wave.Layer) : Prop :=
  ∀ p z, 0 ≤ ((η.val p).ofLp z).re ∧ ((η.val p).ofLp z).im = 0

theorem Low.pair {V : Ultrafilter Index} {ξ η : sections Wave.Layer} (hξ : Low ξ) (hη : Low η) :
    0 ≤ (⟪vector V ξ, vector V η⟫_ℂ).re ∧ (⟪vector V ξ, vector V η⟫_ℂ).im = 0 := by
  have hl := inner_vector V ξ η
  have hp (p : Index) : 0 ≤ (⟪ξ.val p, η.val p⟫_ℂ).re ∧ (⟪ξ.val p, η.val p⟫_ℂ).im = 0 := by
    rw [PiLp.inner_apply, Complex.re_sum, Complex.im_sum]
    have h (z) : 0 ≤ (⟪(ξ.val p).ofLp z, (η.val p).ofLp z⟫_ℂ).re ∧ (⟪(ξ.val p).ofLp z, (η.val p).ofLp z⟫_ℂ).im = 0 := by
      rw [RCLike.inner_apply']
      change 0 ≤ (star _ * _ : ℂ).re ∧ (star _ * _ : ℂ).im = 0
      simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        (hξ p z).2, (hη p z).2]
      simpa using mul_nonneg (hξ p z).1 (hη p z).1
    exact ⟨Finset.sum_nonneg fun z _ => (h z).1, Finset.sum_eq_zero fun z _ => (h z).2⟩
  exact ⟨ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp hl) fun p => (hp p).1,
    tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hl)
      (tendsto_const_nhds.congr fun p => ((hp p).2).symm)⟩

private theorem nonneg_iff (w : ℂ) : 0 ≤ w ↔ 0 ≤ w.re ∧ w.im = 0 := by
  rw [Complex.le_def]
  exact and_congr Iff.rfl eq_comm

private theorem direction_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H)
    (h : 0 ≤ ⟪x, y⟫_ℂ) : 0 ≤ ⟪direction x, y⟫_ℂ := by
  rw [direction, inner_smul_left, map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv]
  exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr (norm_nonneg _))) h

private theorem scale_apply {p : Index} (c : ℂ) (v : Wave.Layer p) (z : UniqueCFT.Entropy.Pattern (Patch.total p)) :
    (c • direction v).ofLp z = c * ((‖v‖ : ℂ)⁻¹ * v.ofLp z) := rfl

private theorem sample_nonneg (p : Index) {s : Finset Bit} (x : Row s)
    (z : UniqueCFT.Entropy.Pattern (Patch.total p)) : 0 ≤ (sampleAtom p x).ofLp z := by
  have hs : (0 : ℂ) ≤ Wave.state.val p z := by
    change (0 : ℂ) ≤ (Real.sqrt (UniqueCFT.Entropy.weight
      (QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.data
        (QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.sample p.2.1)) z) : ℂ)
    exact Complex.zero_le_real.mpr (Real.sqrt_nonneg _)
  unfold sampleAtom
  split_ifs with h
  · change (0 : ℂ) ≤ if Wave.restrictBits h z = x then Wave.state.val p z else 0
    split_ifs
    · exact hs
    · exact le_rfl
  · exact le_rfl

/-- Plane functions restrict to nonnegative vectors of the samples. -/
theorem Upper.push {ξ : sections (family ν)} (hξ : Upper ξ) : Low (push ν ξ) := by
  intro p z
  rw [← nonneg_iff, push_apply]
  change 0 ≤ (frame (fun z => sampleAtom p z) ((frame (fun z : Row (selected ν p) => atom ν z)).adjoint
    (ξ.val p.1))).ofLp z
  rw [frame_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [frame_coeff, scale_apply]
  refine mul_nonneg (direction_nonneg _ _ ?_) (mul_nonneg ?_ ?_)
  · rw [nonneg_iff]
    refine inner_positive ?_ (hξ p.1)
    filter_upwards [atom_ae ν j] with w hw
    change 0 ≤ ((atom ν j).val w).re ∧ ((atom ν j).val w).im = 0
    rw [hw]
    by_cases h : w ∈ hit j <;> simp [h]
  · rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (norm_nonneg _))
  · exact sample_nonneg p j z

variable (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
  (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

/-- A physical vector realized by a nonnegative section of the samples is in the cone. -/
theorem upper_of_low {x : Hilbert hν (nested_le U hW) ht} {η : sections Wave.Layer} (hη : Low η)
    (hx : realize hν (nested_le U hW) ht x = vector (nested U W) η) : x ∈ upper hν hW ht := by
  intro ξ hξ
  rw [← (embed hν (nested_le U hW)).inner_map_map, embed_toWhole, hx, embed_vector]
  exact hξ.push.pair hη

/-- A diagonal applied twice keeps the nonnegative sections. -/
theorem Low.square {η : sections Wave.Layer} (hη : Low η) (V : Ultrafilter Index) (f : Arm.Law.FunctionSpace)
    (hf : ∀ p w, |f p w| ≤ 1) :
    ∃ ζ, Low ζ ∧ Arm.Law.op V f hf (Arm.Law.op V f hf (vector V η)) = vector V ζ := by
  refine ⟨act (Arm.Law.seq f hf) (act (Arm.Law.seq f hf) η), fun p z => ?_, ?_⟩
  · change 0 ≤ ((Arm.Law.row f p (Arm.Law.row f p (η.val p))).ofLp z).re ∧
      ((Arm.Law.row f p (Arm.Law.row f p (η.val p))).ofLp z).im = 0
    rw [Arm.Law.row_apply, Arm.Law.row_apply, ← nonneg_iff, ← mul_assoc, ← Complex.ofReal_mul]
    exact mul_nonneg (Complex.zero_le_real.mpr (mul_self_nonneg _)) ((nonneg_iff _).mpr (hη p z))
  · rw [Arm.Law.op, operator_vector, operator_vector]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
