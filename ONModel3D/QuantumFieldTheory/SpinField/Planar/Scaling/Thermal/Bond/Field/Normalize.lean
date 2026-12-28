module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Field.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Integral.Envelope

/-! At a recovered cluster the separated radial unit agrees with the
full covariance unit. The proof keeps both magnetic coordinates and
permits arbitrary overlapping Schwartz windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open Crossing (Spectrum)
open FirstZero.Ball (RealWord)
open Collision (powerKernel)

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {hS : IsRawField S}
    {f : RealTest} {Δ : ℝ} {μ : Spectrum}

theorem Radial.pair (d : Radial Q Δ μ) {x y : Point 2} (hxy : x ≠ y) :
    Equator.Magnetic.kernel Q 2 ![0,0] ![x,y] = powerKernel Δ x y / d.unit.val ^ 2 := by
  erw [d.probe_kernel (n := 2) _ (Matrix.injective_pair_iff_ne.mpr hxy),
    Crossing.pair_of_axis d.conformal d.axis hxy]

theorem Recovers.covariance (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (d : Radial Q Δ μ) :
    Stress.UnitCovariance (Q.map (fun ω => d.unit.val • ω)) Δ := by
  intro i j p q
  have hi := (d.moments 2 ![i,j] ![p,q]).1
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hi
  have he : RealWord (Q.map (fun ω => d.unit.val • ω)) ![i,j] ![p,q] =
      d.unit.val ^ 2 * (if i = j then windowPair Q 0 p q else 0) := by
    have ht := Equator.Rigid.components (Equator.Rigid.cluster_orthogonal hν hS hQ) i j p q
    rw [RealWord, mixedMoment_map_smul]
    refine congrArg (d.unit.val ^ 2 * ·) (ht.trans ?_)
    simp only [RealWord,mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one,windowPair]
    rfl
  simp only [RealWord, mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at he
  dsimp only
  by_cases hij : i = j
  · simp only [ite_eq_left hij] at he ⊢
    let K (u : Point 2 × Point 2) :=
      2 * Equator.Magnetic.kernel Q 2 ![0,0] ![u.1,u.2] * p u.1 * q u.2
    let c := d.unit.val ^ 2 / 2
    have hmul : (fun u => c * K u) =ᵐ[volume]
        (fun u => powerKernel Δ u.1 u.2 * p u.1 * q u.2) := by
      filter_upwards [Collision.ae_ne] with u hu
      have hp : 0 < d.unit.val := d.unit.property
      unfold c K
      rw [d.pair hu]
      field_simp
    obtain ⟨hK,hh⟩ := h.represents hν hf hQ p q
    refine ⟨(hK.const_mul c).congr hmul,hi,?_⟩
    refine he.trans (Eq.trans ?_ (integral_congr_ae hmul))
    rw [integral_const_mul]
    change Collision.pair Q p q = ∫ u, K u at hh
    rw [← hh, Collision.pair]
    unfold c
    ring
  · simp only [ite_eq_right hij] at he ⊢
    rw [mul_zero] at he
    exact ⟨integrable_zero _ _ _,hi,he.trans (by simp)⟩

/-- Recover the stronger dipole datum from one separated normalization. -/
def Radial.dipole (d : Radial Q Δ μ) (h : Recovers ν hS f)
    (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) :
    Dipole Q Δ μ :=
  ⟨d.unit,d.M,d.K,d.moments,d.separated,d.conformal,h.covariance hν hf hQ d,
    d.resolution,d.spin,d.lower,d.upper⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
