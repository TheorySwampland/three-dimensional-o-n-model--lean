module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Seminorm

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Finite.Bias
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Actual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On the same centered lattice, the residuals are homogeneous and the two absolute estimates follow from a single scaled annulus estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Chain.Scale.Report.Gain.Carrier (reader)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {L m n b : ℕ}
    {S : Finset Site} {D E : Set Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site}
    {r δ η M K : ℝ} {k : ℕ}

namespace Kernel

def recentered (T : Kernel (↥S → A) J) (P : Sensor A 0 L) (z : Site) (i : J) :=
  T.obs P i ∘ StatisticalMechanics.shift (-z)

theorem recentered_random (T : Kernel (↥S → A) J) (P : Sensor A 0 L) (z : Site) :
    Random (T.recentered P z) := by
  refine ⟨fun i => ?_,fun i _ => T.obs_nonneg P i _,fun _ => T.obs_total P _⟩
  have hb : IsBoundedObservable (T.obs P i) :=
    ⟨(T.obs_test P i).1,1,(T.obs_test P i).2⟩
  exact hb.translate _

theorem shifted_smul (P : Sensor A 0 L) (R : Kernel (↥S → A) I) (z : Site)
    (a : ℝ) (f : I → ℝ) :
    R.shifted P z (a • f) = a • R.shifted P z f := by
  funext σ
  simp only [shifted,value,Function.comp_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm ..

end Kernel

def Residual (Q : Model (↥S → A)) (T : Kernel (↥S → A) J) (R : Kernel (↥S → A) I)
    (P : Sensor A 0 L) (z : Site) (m : ℕ) (η : ℝ) :=
  ∀ n ≥ m, ∀ f : I → ℝ, (∀ i, |f i| ≤ 1) →
    ∑ o, wallReading (freeCube n)
      (bias (T.recentered P z) (Q.average T R f) (R.shifted P z f) o) m ≤ η

namespace Residual

variable (h : Residual Q T R P z m η)

include h

theorem scale (hn : m ≤ n) (f : I → ℝ) (hK : 0 ≤ K) (hf : ∀ i, |f i| ≤ K) :
    ∑ o, wallReading (freeCube n)
      (bias (T.recentered P z) (Q.average T R f) (R.shifted P z f) o) m ≤ η*K := by
  let g := K⁻¹ • f
  have hg (i : I) : |g i| ≤ 1 := by
    rw [show g i = K⁻¹*f i from rfl,abs_mul,abs_of_nonneg (inv_nonneg.mpr hK)]
    exact (mul_le_mul_of_nonneg_left (hf i) (inv_nonneg.mpr hK)).trans
      (by
        rcases hK.eq_or_lt with he | he
        · rw [← he,mul_zero]; exact zero_le_one
        exact (inv_mul_cancel₀ he.ne').le)
  have he : f = K • g := by
    rcases hK.eq_or_lt with hK | hK
    · funext i
      rw [← hK,zero_smul,Pi.zero_apply]
      exact abs_nonpos_iff.mp ((hf i).trans_eq hK.symm)
    exact (smul_inv_smul₀ hK.ne' f).symm
  have hv (o : J) : bias (T.recentered P z) (Q.average T R f) (R.shifted P z f) o =
      K • bias (T.recentered P z) (Q.average T R g) (R.shifted P z g) o := by
    have hh : Q.average T R f o = K * Q.average T R g o := by
      rw [he,Model.average,Model.average,mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm ..
    have hu : R.shifted P z f = K • R.shifted P z g := by rw [he,Kernel.shifted_smul]
    funext σ
    rw [bias,hh,hu,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,bias]
    ring
  simp only [hv,wallReading_smul,abs_of_nonneg hK,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (h n hn g hg) hK).trans_eq (mul_comm ..)

end Residual

namespace Residual

variable (h : Residual Q T R P z m η)
include h

theorem transfer (hm : 0 < m) (hn : m ≤ n)
    (f : I → ℝ) (hK : 0 ≤ K) (hf : ∀ i, |f i| ≤ K) :
    prediction (R.shifted P z f - T.shifted P z (Q.average T R f)) n ≤ η*K :=
  ((T.recentered_random P z).resample (hm.trans_le hn) hn
    (R.shifted_bounded P z f) (Q.average T R f)).trans (h.scale hn f hK hf)

theorem advance (hm : 0 < m) (f : I → ℝ) (hK : 0 ≤ K) (hf : ∀ i, |f i| ≤ K)
    (b : ℕ) :
    (T.reference P z m b).mean (Q.average T R f) ≤
      (R.reference P z m b).mean f + η*K := by
  rw [Kernel.reference_mean,Kernel.reference_mean]
  exact ((T.recentered_random P z).positive hm le_rfl (R.shifted_bounded P z f)
    (Q.average T R f)).trans (add_le_add le_rfl (h.scale le_rfl f hK hf))

theorem wall (hm : 0 < m) (hn : n ≤ m)
    (hT : ∀ i, DependsOn (T.recentered P z i) (box (n-1) : Set Site)ᶜ)
    (f : I → ℝ) (hK : 0 ≤ K) (hf : ∀ i, |f i| ≤ K) (b : ℕ) :
    (T.reference P z m b).absMean (Q.average T R f) ≤
      wallReading (freeCube m) (R.shifted P z f) n + η*K := by
  rw [Scalar.Charge.absMean,Kernel.reference_mean]
  exact ((T.recentered_random P z).payment hm hn (R.shifted_bounded P z f) hT
    (Q.average T R f)).trans (add_le_add le_rfl (h.scale le_rfl f hK hf))

end Residual

namespace Kernel

theorem compare_free (hn : 0 < n) (hm : n ≤ m)
    (hd : Forward ν M) (hu : R.Housed P z n)
    (b : ℕ) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (R.reference P z m b).mean f ≤ M * (R.reference P z n m).mean f := by
  rw [reference_mean,reference_mean]
  have hh := (hd.2 n hn _ (R.shifted_bounded P z f) (hu f)).2 m hm
  simpa only [abs_of_nonneg (R.shifted_nonneg P z hf _)] using hh

theorem compare_wall (hn : 0 < n) (hm : n ≤ m)
    (hd : Forward ν M) (hu : R.Housed P z n)
    (f : I → ℝ) :
    wallReading (freeCube m) (R.shifted P z f) n ≤
      M * (R.reference P z n m).inner f := by
  have hb := R.shifted_bounded P z f
  have hh := (hd.2 n hn _ (hb.gibbsAverage (box (n-1)))
    ((wall_dependsOn hn hb.1 (hu f)).mono (coe_subset.mpr Finset.sdiff_subset))).2 m hm
  exact hh.trans_eq (congrArg (M*·) (prediction_wall hb.1 n).symm)

end Kernel

namespace Residual

variable (h : Residual Q T R P z m η)
include h

theorem previous (hn : 0 < n) (hm : n ≤ m)
    (hd : Forward ν M) (hu : R.Housed P z n)
    (hT : ∀ i, DependsOn (T.recentered P z i) (box (n-1) : Set Site)ᶜ)
    (f : I → ℝ) (hK : 0 ≤ K) (hf : ∀ i, |f i| ≤ K) (b : ℕ) :
    (T.reference P z m b).absMean (Q.average T R f) ≤
      M * (R.reference P z n m).inner f + η*K :=
  (h.wall (hn.trans_le hm) hm hT f hK hf b).trans
    (add_le_add (Kernel.compare_wall hn hm hd hu f) le_rfl)

theorem mass (hn : 0 < n) (hm : n ≤ m)
    (hd : Forward ν M) (hu : R.Housed P z n)
    (f : I → Direction) (hK : 0 ≤ K) (hf : ∀ i, testNorm k r (f i) ≤ K) (b : ℕ) :
    (T.reference P z m b).mean (Q.average T R (fun i => testNorm k r (f i))) ≤
      M * (R.reference P z n m).mass k r f + η*K :=
  (h.advance (hn.trans_le hm) _ hK (fun i =>
    (abs_of_nonneg (apply_nonneg ..)).trans_le (hf i)) b).trans
      (add_le_add (Kernel.compare_free hn hm hd hu b _ fun _ => apply_nonneg ..) le_rfl)

end Residual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
