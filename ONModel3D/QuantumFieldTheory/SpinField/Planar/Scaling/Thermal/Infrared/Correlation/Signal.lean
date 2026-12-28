module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Integral

/-! Pointwise singlet signal for two arbitrary separated pairs. The
remainder bound is numerical and uniform in the four coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry
open Stress.Insertion
open Stress.Insertion.Radial hiding step
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (plain traceAt pairAt vacuum shift)
open Stress.Fixed.Shell.Plane (radius_sub)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ e a : ℝ} {u v : Config 2 2}

open Reheat.Reconstruction
open Reheat.Reconstruction.Moment (Regular)
open Channel (ground)

variable {h : Dose.Leg.Geometry K Δ}

def coupling (Δ e : ℝ) (u : Config 2 2) := chord Δ u * (radius (offset u))^e

theorem coupling_pos (Δ e : ℝ) (hu : Small u) : 0 < coupling Δ e u :=
  mul_pos (chord_pos Δ hu.good) (Real.rpow_pos_of_pos (radius_pos (offset_ne hu)) _)

structure Level (h : Dose.Leg.Geometry K Δ) (e a : ℝ) : Prop where
  low : 0 ≤ Δ
  high : Δ ≤ 1
  vacuum : Pair.UnitVacuum K Δ
  wick : Sphere.Separated K Δ
  pos : 0 < e
  gap : e < a
  eigen : Eigen (magneticExtension K) Δ e (ground h e)
  nonzero : ground h e ≠ 0
  residual : ∀ u, Small u → charge K Δ u - coupling Δ e u • ground h e ∈
    (Radial.Band (magneticExtension K) Δ a)ᗮ

theorem Level.eigen_smul (hl : Level h e a) (c : ℝ) :
    Eigen (magneticExtension K) Δ e (c • ground h e) := by
  intro t ht
  rw [map_smul,hl.eigen _ ht,smul_comm]

def main (h : Dose.Leg.Geometry K Δ) (e : ℝ) (u v : Config 2 2) :=
  Moment.weight e 1 * (coupling Δ e u * coupling Δ e v * ‖ground h e‖^2)

theorem main_pos (hl : Level h e a) (hu : Small u) (hv : Small v) : 0 < main h e u v :=
  mul_pos (Moment.weight_pos _ _) (mul_pos
    (mul_pos (coupling_pos _ _ hu) (coupling_pos _ _ hv))
    (sq_pos_of_pos (norm_pos_iff.mpr hl.nonzero)))

theorem signal (hl : Level h e a) (hu : Small u) (hv : Small v) :
    Regular (fun k => (⟪charge K Δ u,flow (magneticExtension K) Δ (tick (k+1))
      (charge K Δ v)⟫_ℝ - Moment.weight e k * main h e u v) / Moment.weight a k) 36 := by
  refine mono (reading h.conformal h.bounded (hl.pos.trans hl.gap).le hl.gap.le
    (hl.eigen_smul _) (hl.eigen_smul _) (hl.residual _ hu) (hl.residual _ hv) ?_) ?_
  · intro k
    rw [main,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,mul_assoc]
  have hh {w} (hw : Small w) := charge_bound h hl.vacuum hl.wick hl.low hl.high hw
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (hh hu) 2,
    pow_le_pow_left₀ (norm_nonneg _) (hh hv) 2]

structure Shell (u v : Config 2 2) : Prop where
  far : ∀ i, 1 ≤ radius (u i)
  outer : Small (inverted u)
  inner : Small ((2:ℝ) • v)

theorem Shell.ne (hs : Shell u v) (i : Fin 2) : u i ≠ 0 := by
  intro hz
  have hh := hs.far i
  rw [hz] at hh
  norm_num [radius] at hh

theorem price_pos (Δ : ℝ) (hs : Shell u v) : 0 < price Δ u :=
  mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (inv_pos.mpr
    (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (radius_pos (hs.ne i)) _))

theorem price_le (hl : 0 ≤ Δ) (hr : Δ ≤ 1) (hs : Shell u v) : price Δ u ≤ 4 := by
  have hh : Pair.prefactor Δ u ≤ 1 := by
    rw [Pair.prefactor,Fin.prod_univ_two]
    exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (hs.far 0) (by positivity))
      (Real.one_le_rpow (hs.far 1) (by positivity)))
  refine (mul_le_of_le_one_right (Real.rpow_nonneg zero_le_two _) hh).trans ?_
  exact (Real.rpow_le_rpow_of_exponent_le one_le_two
    (show 2*Δ ≤ (2:ℝ) by linarith only [hr])).trans_eq (by norm_num)

def coefficient (h : Dose.Leg.Geometry K Δ) (e : ℝ) (u v : Config 2 2) :=
  price Δ u * main h e (inverted u) ((2:ℝ) • v)

theorem coefficient_pos (hl : Level h e a) (hs : Shell u v) : 0 < coefficient h e u v :=
  mul_pos (price_pos _ hs) (main_pos hl hs.outer hs.inner)

theorem expansion (hl : Level h e a) (hs : Shell u v) :
    Regular (fun k => (dyadic K Δ u v k - Moment.weight e k * coefficient h e u v) /
      Moment.weight a k) 144 := by
  refine mono (scaled (signal hl hs.outer hs.inner) (price_pos Δ hs).le ?_) ?_
  · intro k
    rw [dyadic_eq h hl.vacuum hs.ne hs.outer.good hs.inner.good,coefficient]
    ring
  linarith only [price_le hl.low hl.high hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
