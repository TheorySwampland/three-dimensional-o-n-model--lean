module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible.Axis
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Contact
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Reconstruction

/-! Two laws with a common homogeneous separated table can differ
on pairs only by a diagonal trace. Its scaling is the volume scaling,
so a strict subvolume exponent kills it on every probe. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Selection.Observation (variance variance_trace fromMesh_smul probe_square_ne_zero)
open Selection.Separate (FromMesh read exists_fromMesh)
open Orbit (deviation pullLaw deviation_pull deviation_map_smul)
open Scaling.Dilation (probe)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P Q : FieldLaw 2}
    {M N : MomentFamily 2} {Δ : ℝ}

theorem normalized_mesh (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hu : 0 < line Q 1)
    (hm : RepresentsMoments (normalizedLaw Q) M) : FromMesh M := by
  obtain ⟨_, hn, hs⟩ := exists_fromMesh hν hS hp hQ
  obtain ⟨_, _, hr, _⟩ := Magnetic.reconstructs hν hS hp hQ
  obtain rfl := hn.unique hr.1
  let c := normalizer Q hu
  rw [hm.unique (reconstructs_smul hr c).1]
  exact fromMesh_smul hs c

private theorem square (Q : FieldLaw 2) (p : RealTest) : variance Q p = Orbit.deviation p Q ^ 2 := by
  rw [Orbit.deviation, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  simp only [variance, FirstZero.Ball.RealWord, mixedMoment, Fin.prod_const]
  rfl

private theorem pull (hs : Scales Q Δ) (r : Spacing) :
    variance Q (probe r p) = (r.val ^ (Δ - 3)) ^ 2 * variance Q p := by
  have he : pullLaw r Q = Q.map (fun ω => r.val ^ (Δ - 3) • ω) := hs r
  rw [square, ← deviation_pull, he, deviation_map_smul _ _ (Real.rpow_pos_of_pos r.property _).le,
    mul_pow, square]

theorem variance_eq (hm : RepresentsMoments P M) (hn : RepresentsMoments Q N)
    (hm' : FromMesh M) (hn' : FromMesh N) (he : ∀ i, read i P = read i Q)
    (hp : p ≠ 0) (hs : Scales P Δ) (ht : Scales Q Δ) (hd : Δ < 3/2) :
    variance P p = variance Q p := by
  let r : Spacing := ⟨2, two_pos⟩
  have h := variance_trace hm hn hm' hn' he p (probe r p)
  have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  have hi : (∫ x, probe r p x ^ 2) = (r.val ^ 3)⁻¹ * (∫ x, p x ^ 2) := by
    simpa only [smul_eq_mul, hdim] using!
      Measure.integral_comp_smul_of_nonneg volume (fun x => p x ^ 2) r.val (hR := r.property.le)
  rw [pull hs, pull ht, ← mul_sub, hi, mul_assoc ((r.val ^ 3)⁻¹), mul_left_comm ((r.val ^ 3)⁻¹)] at h
  have hz : (r.val ^ (Δ - 3)) ^ 2 < (r.val ^ 3)⁻¹ := by
    rw [← Real.rpow_mul_natCast r.property.le, ← Real.rpow_natCast, ← Real.rpow_neg r.property.le]
    apply Real.rpow_lt_rpow_of_exponent_lt (show 1 < r.val from one_lt_two)
    push_cast
    linarith only [hd]
  exact sub_eq_zero.mp (of_not_not fun hw =>
    hz.ne (mul_right_cancel₀ hw (mul_left_cancel₀ (probe_square_ne_zero hp) h)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible
