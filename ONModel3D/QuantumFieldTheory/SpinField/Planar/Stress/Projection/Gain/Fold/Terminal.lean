module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Projection.Moment

/-!
# Terminal estimate from two separated wall predictions

Cutting out the two prediction cubes turns the sixth moment of the
product into a product of sixth moments. The odd projection is a
contraction after division by two.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


open Displacement.Posterior (Local normMoment)
open Displacement.Report (wall)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {u v : Site} {t l e : ℕ} {C A D B q Z : ℝ}

theorem moment_pair (hC : Posterior.Costs e C A) (ht : e ≤ t)
    (hu : u ∈ box l) (hv : v ∈ box l) (hd : 16*(t:ℝ) < dist u v)
    (hX : Local t X) (hY : Local t Y)
    (hD : 0 < D) (h₁ : normMoment t 6 X ≤ D * Z^6) (h₂ : normMoment t 6 Y ≤ D * Z^6) :
    moment (t+l) (shift u X * shift v Y) ≤ ((1+C*D)*Z^2)^6 := by
  have hu' : u ∈ box (2*(t+l)) := Cut.box_subset (by omega) hu
  have hv' : v ∈ box (2*(t+l)) := Cut.box_subset (by omega) hv
  have he := hC.two ht (by omega : 2*t ≤ 2*(t+l)) hu' hv' hd (hX.magnitude 6) (hY.magnitude 6)
  have h₃ : moment (t+l) (shift u X * shift v Y) ≤
      C^2 * (normMoment t 6 X * normMoment t 6 Y) := by
    simpa only [moment, sixth, normMoment, shift, Function.comp_apply, Pi.mul_apply, abs_mul,
      mul_pow, Posterior.magnitude, abs_pow, abs_abs] using he
  have hc := hC.pos
  refine h₃.trans ((mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂
    (Posterior.normMoment_nonneg ..) (by positivity)) (sq_nonneg C)).trans ?_)
  have h₄ : (C*D)^2 ≤ (1+C*D)^6 := (pow_le_pow_left₀ (by positivity)
    (le_add_of_nonneg_left zero_le_one) 2).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by decide))
  linarith only [mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ Z^12)]

theorem terminal (hν : IsFreeBoundaryState betaChi ν) (hC : Posterior.Costs e C A)
    (ht : e ≤ t) (hr : r < t+l) (hs : t+l < s)
    (hu : u ∈ box l) (hv : v ∈ box l) (hd : 16*(t:ℝ) < dist u v)
    (hX : Local t X) (hY : Local t Y) (hx : Internal X) (hy : Internal Y)
    (hD : 0 < D) (hz : 0 < Z)
    (h₁ : normMoment t 6 (wall t X) ≤ D * Z^6) (h₂ : normMoment t 6 (wall t Y) ≤ D * Z^6)
    (he : Earlier ν B q r r s (.axial 0)) :
    mirror ν (skew (shift u X * shift v Y)) s ≤ 2 * bound B q (t+l) s ((1+C*D)*Z^2) := by
  have ht' : 0 < t := by have := hC.lower; omega
  let W := shift u (wall t X) * shift v (wall t Y)
  have hw : Local (t+l) W := ((hX.wall ht').translate hu).mul ((hY.wall ht').translate hv)
  have hw' : Internal W :=
    ((hx.wall hX.bounded.1 t).shift u).mul ((hy.wall hY.bounded.1 t).shift v)
  have htest : Test (t+l) (skew W) (.axial 0) :=
    ⟨(local_skew hw).bounded, (local_skew hw).depends, hw'.skew.fixed,
      fun ω => congrFun (flip_skew W) ω⟩
  have hm := moment_pair hC ht hu hv hd (hX.wall ht') (hY.wall ht') hD h₁ h₂
  have hc := hC.pos
  have h := he (t+l) s hr.le (by omega) hs.le (by omega) _ _
    (Report.unit_test htest (1/2)) (by positivity)
    ((Report.Projection.skew_moment _ hw.bounded).trans hm)
  rw [Shell.mirror_smul, abs_of_pos (by norm_num : 0 < (1:ℝ)/2)] at h
  exact (mirror_update hν ht' hd hu hv hs hX hY).trans (by linarith only [h])

theorem separation {l t : ℕ} (ht : 8*t < l) :
    16*(t:ℝ) < dist (-offset l) (offset l) := by
  rw [dist_eq_norm]
  refine lt_of_lt_of_le ?_ (norm_le_pi_norm _ 0)
  rw [Int.norm_eq_abs, Pi.sub_apply, Pi.neg_apply, offset, Pi.single_eq_same]
  exact_mod_cast (by rw [abs_of_nonpos (by omega)]; omega : (16:ℤ)*t < |-(l:ℤ)-l|)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
