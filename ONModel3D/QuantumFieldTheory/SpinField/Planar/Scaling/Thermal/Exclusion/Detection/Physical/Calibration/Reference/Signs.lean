module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Act
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Cone.Layer

/-! On every sample the unclipped projection of the positive vacuum
dominates the same projection with the two clipping factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Reference

open Critical (Spacing)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra (act sections vector operator operator_vector)
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Arm
open Planar.Recovery.Plane.Arm.Product.Reset (reset clip clip_bound weighted)
open Thermal.Dose.Transport.Physical (Low)
open scoped Classical ComplexOrder

variable {η ξ : sections Wave.Layer}

private theorem nonneg_iff (w : ℂ) : 0 ≤ w ↔ 0 ≤ w.re ∧ w.im = 0 := by
  rw [Complex.le_def]
  exact and_congr Iff.rfl eq_comm

private theorem low_add (h : Low η) (k : Low ξ) : Low (η + ξ) := by
  intro p w
  exact (nonneg_iff _).mp (add_nonneg ((nonneg_iff _).mpr (h p w)) ((nonneg_iff _).mpr (k p w)))

private theorem low_clip {f : Law.FunctionSpace} (hf : ∀ p w, |f p w| ≤ 1)
    (hg : ∀ p w, 0 ≤ f p w) (h : Low η) :
    Low (act (Law.seq f hf) η) ∧ Low (η - act (Law.seq f hf) η) := by
  constructor
  · intro p w
    change 0 ≤ ((Law.row f p (η.val p)).ofLp w).re ∧ ((Law.row f p (η.val p)).ofLp w).im = 0
    rw [Law.row_apply,← nonneg_iff]
    exact mul_nonneg (Complex.zero_le_real.mpr (hg p w)) ((nonneg_iff _).mpr (h p w))
  intro p w
  rw [← nonneg_iff]
  change 0 ≤ (η.val p).ofLp w - (Law.row f p (η.val p)).ofLp w
  rw [Law.row_apply,← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub]
  exact mul_nonneg (Complex.zero_le_real.mpr (sub_nonneg.mpr (le_of_abs_le (hf p w))))
    ((nonneg_iff _).mpr (h p w))

theorem low_reset (a : ℕ → Spacing) (X Z : Set ℂ) (hd : Disjoint X Z)
    (h : Low η) : Low (act (reset a X Z hd) η) := by
  intro p w
  rw [← nonneg_iff]
  let u := Hole.Assembly.single (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits_le a Z p)
  let E := Hole.Project.entries (Patch.total p) (Law.bits a X p) u
  change 0 ≤ (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Law.Words p) E (η.val p)).ofLp w
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ ((nonneg_iff _).mpr (h p y))
  unfold E
  rw [Hole.Project.entries_apply]
  split
  · exact Complex.zero_le_real.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  exact le_rfl

theorem vacuum_low : Low Wave.state := fun _ _ => ⟨Real.sqrt_nonneg _,rfl⟩

theorem slack (V : Ultrafilter Index) (a : ℕ → Spacing) (X Z Y : Set ℂ) (hd : Disjoint X Z) :
    ∃ η, Low η ∧
      operator V (reset a X Z hd) (vector V Wave.state) -
        weighted V a X Z Y hd (vector V Wave.state) = vector V η := by
  let R := Law.seq (clip a X Z Y) (clip_bound a X Z Y)
  let T := reset a X Z hd
  have h {ξ} (hx : Low ξ) : Low (act R ξ) ∧ Low (ξ - act R ξ) :=
    low_clip _ (fun p w => (Product.Reset.Finite.clip_mem (Hole.Layer.law p)
      (Law.bits_le a X p) (Law.bits_le a Z p) (Law.bits a Y p) w).1) hx
  have h₁ := (h (low_reset a X Z hd vacuum_low)).2
  have h₂ := (h (low_reset a X Z hd (h vacuum_low).2)).1
  refine ⟨_,low_add h₁ h₂,?_⟩
  change operator V T (vector V Wave.state) -
      operator V R (operator V T (operator V R (vector V Wave.state))) =
    vector V ((act T Wave.state - act R (act T Wave.state)) +
      act R (act T (Wave.state - act R Wave.state)))
  simp only [map_sub,← operator_vector,sub_add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Reference
end
