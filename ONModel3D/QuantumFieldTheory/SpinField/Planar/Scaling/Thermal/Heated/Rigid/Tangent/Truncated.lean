module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent.Covariance
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Two centered bonds in a table and in a row. Truncating the
temperature far away costs a small multiple of the squared price
of a single bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent

open Critical Collision Finset Filter MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Insertion (Base centered centered_continuous centered_mean)
open Exterior.Forest (Spaced)
open Dose.Prediction (Clear)
open Reheat (row)
open Detect (Row)
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {M R r : ℕ} {t δ C D A : ℝ} {z : Fin 2 → LatticeBond}

def edgePair (μ : State) (z : Fin 2 → LatticeBond) :=
  ∫ σ, centered μ (z 0).2 (moveSpin (z 0).1 σ) *
    centered μ (z 1).2 (moveSpin (z 1).1 σ) ∂μ.toMeasure

private theorem comparison {P e x y a b : ℝ} (hP : 0 < P) (he : 0 ≤ e) (he' : e ≤ 1)
    (h : |x-y| ≤ D * (e * (C*A * (C*A))))
    (ha : |a| ≤ D * (e * (C*A))) (hb : |b| ≤ D * (e * (C*A))) :
    |P⁻¹ ^ 2 * (x - a*b) - P⁻¹ ^ 2 * y| ≤ (D+D^2)*C^2 * e * (A / P)^2 := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),sub_right_comm]
  have hm := mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  rw [← abs_mul] at hm
  have h₂ : D * (e * (C*A)) * (D * (e * (C*A))) ≤ D^2 * C^2 * A^2 * e := by
    calc
      _ = D^2 * C^2 * A^2 * (e*e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left he he') (by positivity)
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h (hm.trans h₂)))
    (sq_nonneg _)).trans_eq ?_
  field_simp

theorem pair_error (b : Base ν S hS p) (ht : Insertion.Truncates C D)
    (hμ : Row (temperature betaChi (Unit.T ν) R t) (row (Unit.T ν) t R))
    (hR : 0 < R) (hM : 4 ≤ M)
    (hin : ∀ i, (z i).1 ∈ box R) (hz : Clear (fun i => (z i).1) (fun _ => r) univ)
    (hi : ∀ i, move (z i).1 (box (4*r)) ⊆ box (2*R))
    (hf : ∀ j, Insertion.Factor (temperature betaChi (Unit.T ν) R t)
      (centered (row (Unit.T ν) t R) j) r A) :
    |pairTable ν (4*M) R t z - (Unit.p ν R)⁻¹^2 * edgePair (row (Unit.T ν) t R) z| ≤
      (D+D^2)*C^2 * (2/(M:ℝ))^(1/2 : ℝ) * (A / Unit.p ν R)^2 := by
  let β := temperature betaChi (Unit.T ν) R t
  let μ := row (Unit.T ν) t R
  let τ := Dose.table ν (Unit.T ν) (4*M) R t
  let e := (2/(M:ℝ))^(1/2:ℝ)
  obtain ⟨_,ht',htr⟩ := ht
  have hτ : Insertion.Interior β (box (4*(M*R))) C τ := by
    rw [← mul_assoc]
    exact ht' ν b.free (Unit.T ν) _ _ _ ⟨hμ.pos.le,hμ.le⟩
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr (by omega)
  have he : (((2*R:ℕ):ℝ) / (M*R:ℕ))^(1/2 : ℝ) = e := by
    have hr : (0:ℝ) < R := Nat.cast_pos.mpr hR
    unfold e
    congr 1
    push_cast
    field_simp
  have he' : e ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one hM').mpr
    (by exact_mod_cast (by omega : 2 ≤ M))) (by norm_num)
  have hMR : 2*(2*R) ≤ M*R := by rw [← mul_assoc]; exact Nat.mul_le_mul_right R hM
  let X i : Observable := fun σ => centered μ (z i).2 (moveSpin (z i).1 σ)
  have hX (i) : Continuous (X i) := (centered_continuous μ _).comp (continuous_shift _)
  have h₂ := htr β μ hμ τ (2*R) (M*R) hτ (by omega) hMR (fun i => (z i).1) (fun _ => r)
    (fun i => centered μ (z i).2) (fun _ => A) hz hi (fun i => hf _)
  simp only [Fin.prod_univ_two,he] at h₂
  have h₁ (i : Fin 2) : |∫ σ, X i σ ∂τ.toMeasure| ≤ D * (e * (C*A)) := by
    have hh := htr β μ hμ τ (2*R) (M*R) hτ (by omega) hMR (I := Unit) (fun _ => (z i).1)
      (fun _ => r) (fun _ => centered μ (z i).2) (fun _ => A)
      (fun _ _ => ⟨(hz i (mem_univ _)).1,fun _ hn => (hn (Subsingleton.elim _ _)).elim⟩)
      (fun _ => hi i) (fun _ => hf _)
    simp only [univ_unique,prod_singleton,he] at hh
    have hzero : ∫ σ, centered μ (z i).2 (moveSpin (z i).1 σ) ∂μ.toMeasure = 0 :=
      (hμ.integral_translate _ (centered_continuous μ _).measurable).trans (centered_mean μ _)
    rwa [hzero,sub_zero] at hh
  have hin' (i) : (z i).1 ∈ box (4*M*R) :=
    Critical.Cut.box_subset (Nat.le_mul_of_pos_left _ (by omega)) (hin i)
  have hmark (i) (σ) : Dose.Forest.thermal ν (Unit.T ν) (4*M) R (z i) σ =
      (Unit.p ν R)⁻¹ * ((readings ν (bondValue 2 (0,(z i).2)) -
        ∫ τ, bondValue 2 (0,(z i).2) τ ∂μ.toMeasure) - X i σ) :=
    Insertion.mark_centered b.free μ hR (z i).2 (hin' i) σ
  simp only [pairTable,hmark]
  rw [Insertion.affine_covariance τ (hX 0) (hX 1)]
  exact comparison (Unit.p_pos b.free R) (show 0 ≤ e by unfold e; positivity) he' h₂ (h₁ 0) (h₁ 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent
end
