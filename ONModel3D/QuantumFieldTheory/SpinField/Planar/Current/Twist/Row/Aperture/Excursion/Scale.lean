module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Mirror.Square
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point

/-! Uniform free and residual estimates with separation at a fixed
dyadic fraction of the macroscopic radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Thermal.Length.Arrival
open Chosen (graph Law)
open scoped ENNReal Classical

variable {N i j t r m : ℕ} {o z : Site} {q : ↥(box N) → ℝ} {a b x y : ↥(box N)}

open Threshold (betaChi_pos free_at_chi axial axial_pos twoPoint_le_axial_of_norm)
open Qualification (amplitude amplitude_pos)
open Charge.Tail (radius)
open Critical (slidingConstant slidingConstant_pos)

variable {ν : Law} {C : ℝ}

structure Scale (ν : Law) (i j : ℕ) (C : ℝ) : Prop where
  pos : 0 < C
  ordinary : ∀ {N : ℕ} {q : ↥(box N) → ℝ} {x z : ↥(box N)}, q ≤ 1 →
    (2:ℝ)^i < dist x.val z.val → response (graph N) q x z ≤ C * axial ν (2^j)
  charge : ∀ {N : ℕ} {q : ↥(box N) → ℝ} {x z : ↥(box N)}, q ≤ 1 →
    (2:ℝ)^i < dist x.val z.val →
      four (graph N) x x z z q ≤ C * amplitude ν (2^j)^2
  mixed : ∀ {N : ℕ} {q : ↥(box N) → ℝ} {x a z : ↥(box N)}, q ≤ 1 →
    (2:ℝ)^i < dist x.val z.val → (2:ℝ)^i < dist x.val a.val →
      four (graph N) x x z a q ≤ C * axial ν (2^j) * amplitude ν (2^j)

theorem weakened (hν : IsFreeBoundaryState betaChi ν) (hq : q ≤ 1) (x y z w : ↥(box N)) :
    four (graph N) x y z w q ≤ fourPoint ν x.val y.val z.val w.val := by
  rw [StatisticalMechanics.free_unique hν free_at_chi]
  exact (Sector.residual_mono (graph N) hq _ _).trans (four_le_free betaChi_pos.le x y z w)

theorem scale (hν : IsFreeBoundaryState betaChi ν) {D : ℝ}
    (hr : ∀ v, Adaptive.Record ν (3/2) D v) (m : ℕ) :
    ∃ C : ℝ, ∀ i j, i+m = j → Scale ν i j C := by
  obtain ⟨Z,hZ,hz⟩ := NearLeg.control hν (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num)
  have hd := zero_lt_one.trans_le (hr 0).one
  let P := D * ((2:ℝ)^m)^3
  let C := max (D^2 * ((2:ℝ)^m)^3) (max (P^2) (Z * (slidingConstant * P) * P))
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left ..)
  refine ⟨C,fun i j hij => ?_⟩
  have hw : NearLeg.width ν (3/2) i ≤ P * amplitude ν (2^j) :=
    (hr j).width_cube hν (by norm_num) hij
  have hg := axial_pos hν (2^j)
  have hb := amplitude_pos hν (2^j)
  refine ⟨hC,?_,?_,?_⟩
  · intro N q x z hq hh
    have h₀ : (↑(2^i:ℕ):ℝ) ≤ ‖z.val-x.val‖ := by
      rw [← dist_eq_norm,dist_comm,Nat.cast_pow,Nat.cast_two]
      exact hh.le
    exact (response_le_twoPoint hν hq x z).trans ((twoPoint_le_axial_of_norm hν h₀).trans
      (((hr j).axial_top hij).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hg.le)))
  · intro N q x z hq hh
    refine (weakened hν hq x x z z).trans ?_
    rw [ResidencePower.fourPoint_kernel hν]
    have hn : x.val-z.val ∉ box (2^i) := by
      rw [Critical.mem_box_norm,← dist_eq_norm,Nat.cast_pow,Nat.cast_two]
      exact not_le.mpr hh
    refine (Charge.kernel_le_axial_of_notMem hν hn).trans ?_
    have he : Charge.axial ν (2^i) = amplitude ν (2^i)^2 :=
      (Real.sq_sqrt (Charge.axial_nonneg hν _)).symm
    rw [he]
    have ht := (Adaptive.amplitude_width (ν := ν) (ρ := 3/2) i).trans hw
    refine (pow_le_pow_left₀ (amplitude_pos hν _).le ht 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (sq_nonneg _)
  · intro N q x a z hq hh ha
    refine (weakened hν hq x x z a).trans ?_
    rw [NearLeg.Mirror.center hν]
    rw [dist_comm,dist_eq_norm] at ha hh
    have hv : (2:ℕ)^i ≤ radius (a.val-x.val) := by
      rw [← NearLeg.cast_radius] at ha
      exact_mod_cast ha.le
    have hi := one_le_pow₀ (show 1 ≤ (2:ℕ) by decide) (n := i)
    have ht : ((2^i:ℕ):ℝ) / radius (a.val-x.val) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (hi.trans hv))).mpr (Nat.cast_le.mpr hv)
    have hs := (Scaling.Record.Axis.density_upper hν hi hv).trans
      (mul_le_mul (mul_le_of_le_one_right slidingConstant_pos.le ht)
        ((hr j).density i m hij) (Threshold.boxDensity_pos hν (by positivity)).le slidingConstant_pos.le)
    have hZ' := zero_lt_one.trans_le hZ
    refine (hz i _ _ hh.le ha.le).trans ?_
    calc
      _ ≤ Z * (slidingConstant * (P * axial ν (2^j))) * (P * amplitude ν (2^j)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs hZ'.le) hw
          (NearLeg.width_pos hν _ _).le (by have := slidingConstant_pos; positivity)
      _ = (Z * (slidingConstant * P) * P) * axial ν (2^j) * amplitude ν (2^j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hg.le) hb.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
end
