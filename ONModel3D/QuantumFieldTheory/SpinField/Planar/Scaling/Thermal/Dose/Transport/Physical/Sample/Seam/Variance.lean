module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Annular tests supported on a shrinking transverse strip have
vanishing variance. The full two-point density dominates both copies
of each attenuated test, including when their supports overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall (vacuum Pair)
open Thermal.Exclusion.Wall.Separation (Annulus Window)
open Uniqueness (Realizes)
open scoped Topology BoundedContinuousFunction

variable {ι : Type} {l : Filter ι} {j : ι → ℕ} {u : ℕ → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {M : FieldLaw 2} {t : ℝ}
    {v : SpinTest 2} {w : ℕ → SpinTest 2}

structure Thin (v : SpinTest 2) (w : ℕ → SpinTest 2) : Prop where
  bound : ∀ n x, ∃ c ∈ Set.Icc (0:ℝ) 1, w n x = c • v x
  away : ∀ x : Point 2, x 1 ≠ 0 → ∀ᶠ n in atTop, w n x = 0

theorem Thin.coordinate (h : Thin v w) (k : Fin (2 : ℕ+)) (n : ℕ) (x : Point 2) :
    |projectTest (N := 2) k (w n) x| ≤ |projectTest (N := 2) k v x| := by
  obtain ⟨c,hc,he⟩ := h.bound n x
  change |w n x k| ≤ |v x k|
  rw [he,PiLp.smul_apply,smul_eq_mul,
    abs_mul,abs_of_nonneg hc.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hc.2

private theorem outside : ∀ᵐ z : Point 2 × Point 2, z.1 1 ≠ 0 := by
  let H : Submodule ℝ (Point 2) := LinearMap.ker
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).toLinearMap
  have hm : volume (H : Set (Point 2)) = 0 := by
    refine Measure.addHaar_submodule (volume : Measure (Point 2)) H fun he => ?_
    have hh : (Pi.single 1 1 : Point 2) ∈ H := he.symm ▸ Submodule.mem_top
    have : (Pi.single 1 1 : Point 2) 1 = 0 := hh
    simp at this
  have he : ∀ᵐ y : Point 2, y 1 ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq,not_not]
    exact hm
  exact Measure.quasiMeasurePreserving_fst.ae he

theorem Thin.pair (h : Thin v w) {K : FirstZero.Heat.Shape}
    (hk : FirstZero.Heat.Represents M K) (k : Fin (2 : ℕ+)) :
    Tendsto (fun n => Collision.pair M (projectTest (N := 2) k (w n)) (projectTest (N := 2) k (w n)))
      atTop (𝓝 0) := by
  let F (g : SpinTest 2) (z : Point 2 × Point 2) :=
    K z.1 z.2 * projectTest (N := 2) k g z.1 * projectTest (N := 2) k g z.2
  have hi (g : SpinTest 2) : Integrable (F g) := (hk _ _).1
  have ht : Tendsto (fun n => ∫ z, F (w n) z) atTop
      (𝓝 (∫ _z : Point 2 × Point 2, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖F v z‖)
      (fun n => (hi _).1) (hi _).norm ?_ ?_
    · intro n
      refine .of_forall fun z => ?_
      simp only [F,Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (h.coordinate k n _) (abs_nonneg _))
        (h.coordinate k n _) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    filter_upwards [outside] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.away z.1 hz] with n hn
    change 0 = K z.1 z.2 * w n z.1 k * w n z.2 k
    rw [hn,PiLp.zero_apply,mul_zero,zero_mul]
  rw [integral_zero] at ht
  exact ht.congr fun _ => (hk _ _).2.symm

theorem Thin.variance (h : Thin v w) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hM : M ∈ clusterLaws ν S p) (k : Fin (2 : ℕ+)) :
    Tendsto (fun n => ∫ ω, (ω (componentTest (N := 2) k (projectTest (N := 2) k (w n))))^2 ∂M.toMeasure)
      atTop (𝓝 0) := by
  obtain ⟨_,hg⟩ := Equator.Rigid.Growth.of_twist hν Current.bounded_twist
  have ht := (h.pair (hg.represents hν hS hp hM) k).div_const 2
  rw [zero_div] at ht
  refine ht.congr fun n => ?_
  rw [Collision.pair,mul_div_cancel_left₀ _ two_ne_zero]
  have hc := Equator.Rigid.cluster_orthogonal hν hS hM
  simpa only [windowPair,sq,Equiv.swap_apply_left] using!
    (Collision.permuted_pair hc (Equiv.swap 0 k) 0 0 (projectTest (N := 2) k (w n))
      (projectTest (N := 2) k (w n))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam
end
