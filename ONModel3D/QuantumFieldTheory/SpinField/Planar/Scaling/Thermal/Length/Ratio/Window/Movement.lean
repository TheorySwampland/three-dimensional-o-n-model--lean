module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label.Square.Local
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Movement

/-! Moving either leg while preserving the second harmonic at the
origin. Only the moving free state is used in the triangle and folded
comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window

open MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian NonGaussian.NearLeg
open Bridge Bridge.Arm
open NonGaussian.Threshold (boxDensity)
open Qualification (amplitude)
open Return (Active)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {i D : ℕ}
    {b u v y : Site} {ρ Z : ℝ}

theorem window_input (hν : Active ν) (hZ : 1 ≤ Z)
    (h : ∀ j < i, Control ν ρ j Z) (hd : 64 * (2:ℝ)^i ≤ D)
    (hb : Outer D b) {S : Finset Site} (hs : ∀ x ∈ S, Inner i x) :
    Input ν ρ i b S (Z * (factor * boxDensity ν D)) := by
  have hp : 0 < (2:ℝ)^i := by positivity
  have hD : 0 < D := Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hd)
  have hf := factor_pos
  have hu := density_pos hν hD
  have ht : factor * boxDensity ν D ≤ Z * (factor * boxDensity ν D) :=
    le_mul_of_one_le_left (by positivity) hZ
  have hc (x) (hx : x ∈ S) := hb.distance hd (show ‖x‖ ≤ (2:ℝ)^i from by
    linarith only [(hs x hx).2,hp])
  have hj {j : ℕ} (hl : 64*2^j ≤ 2^i) : 64*(2:ℝ)^j ≤ 2^i := by exact_mod_cast hl
  refine ⟨by positivity,?_,(point_near hν hD (by linarith [hb.1])).trans ht,
    fun x hx => (point_near hν hD (hc x hx).1).trans ht,?_,?_,?_,?_⟩
  · intro he
    have := hb.1
    rw [← he,norm_zero] at this
    linarith
  · exact fun x hx => by rw [dist_zero_left]; exact (hs x hx).1
  · intro x hx
    rw [dist_eq_norm]
    linarith only [hd,hp,(hc x hx).1]
  · intro j hl x hx t
    apply le_trans _ ht
    apply point_near hν hD
    have ha := norm_le_norm_sub_add (Mirror.tip (2^j) t x) x
    rw [← dist_eq_norm,Mirror.tip_dist,Nat.cast_pow,Nat.cast_two] at ha
    exact (hb.distance hd (by linarith only [ha,(hs x hx).2,hj hl,hp])).1
  · intro j hl x hx t
    have hji : j < i := (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).lt_iff_lt.mp
      (by linarith only [hj hl,show 0 < (2:ℝ)^j by positivity])
    rw [fourPoint_comm_right,Return.Label.center hν]
    have hv : (2:ℝ)^j ≤ ‖Mirror.tip (2^j) t x-x‖ := by
      rw [← dist_eq_norm,Mirror.tip_dist,Nat.cast_pow,Nat.cast_two]
    refine (h j hji _ _ hv (by linarith only [hj hl,(hc x hx).1,hd,hp])).trans ?_
    rw [mul_comm (width _ _ _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (density_near hν hD (hc x hx).1 (hc x hx).2)
        (zero_le_one.trans hZ)) (width_pos hν _ _).le

theorem local_estimate (hν : Active ν) (hi : 5 ≤ i)
    (hu : (2:ℝ)^i ≤ 8*‖u‖) (hv : (2:ℝ)^i ≤ 8*‖v‖) (ρ : ℝ) :
    fourPoint ν 0 0 u v ≤ 4 * (32^ρ * width ν ρ i) * (twoPoint ν u + twoPoint ν v) := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+5 := ⟨i-5,by omega⟩
  have hdist (x : Site) (hx : (2:ℝ)^(j+5) ≤ 8*‖x‖) : Dipole.Label.Far (4 * 2^j) x 0 := by
    rw [Dipole.Label.Far,dist_zero_right]
    push_cast
    rw [pow_add] at hx
    linarith only [hx]
  have ht := Return.Label.local_pair hν (hdist u hu) (hdist v hv)
  rw [sub_zero,sub_zero,Nat.mul_div_cancel_left _ (by decide : 0 < 4)] at ht
  have he : (2:ℝ)^(j+5) / 2^j = 32 := by rw [pow_add]; field_simp; norm_num
  have hb := Long.Range.dyadicWeight_scale (amplitude ν) ρ (show j ≤ j+5 by omega)
  rw [he] at hb
  exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((Long.Range.self_le_dyadicWeight ..).trans hb) (by norm_num))
    (add_nonneg (hν.twoPoint_nonneg _) (hν.twoPoint_nonneg _)))

theorem move_near (hν : Active ν) (hi : 5 ≤ i)
    (hu : (2:ℝ)^i ≤ ‖u‖) (hy : Inner i y) (hv : (D:ℝ) ≤ 8*‖v‖) (hD : 0 < D) (ρ : ℝ) :
    fourPoint ν 0 0 u v ≤ loss ν ρ i D + fourPoint ν 0 0 v (-y) := by
  have hg : twoPoint ν u ≤ twoPoint ν (-y) := by
    rw [hν.twoPoint_neg]
    exact (hν.magnetic_order.le_axis (v := 2^i) (by simpa using hu)).trans
      (hν.magnetic_order.axis_le (NonGaussian.Threshold.Window.shell_natAbs (by simpa using hy.2)))
  have ht := local_estimate hν hi (by linarith [norm_nonneg u] : (2:ℝ)^i ≤ 8*‖u‖)
    (by rw [norm_neg]; exact hy.1 : (2:ℝ)^i ≤ 8*‖-y‖) ρ
  have hwidth := width_pos hν ρ i
  have hl := ht.trans (mul_le_mul_of_nonneg_left (add_le_add hg le_rfl) (by positivity))
  have hp := hν.twoPoint_pos (-y)
  have htri : fourPoint ν 0 0 u v * twoPoint ν (-y) ≤
      fourPoint ν 0 0 u (-y) * twoPoint ν v + fourPoint ν 0 0 v (-y) * twoPoint ν u := by
    exact Return.Label.origin_triangle hν u v (-y)
  have hn : 0 ≤ fourPoint ν 0 0 v (-y) := by
    exact hν.H_nonneg _ _ _
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul]
  refine htri.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hg hn))
  exact (mul_le_mul hl (point_near hν hD hv) (hν.twoPoint_nonneg _)
    (by positivity)).trans_eq (by unfold loss; ring)

theorem move_far (hν : Active ν) (hi : 5 ≤ i)
    (hD : 0 < D) (hd : 64*(2:ℝ)^i ≤ D) (ρ : ℝ) (n : Normal) (k : ℤ)
    (hl : (Charge.latticeFold n k).Lattice) (hv : (Charge.latticeFold n k).commonSide 0 v)
    (hx : (D:ℝ) ≤ 8*‖v‖) (hy : (D:ℝ) ≤ 8*‖n.mirror k (-y)‖) :
    fourPoint ν 0 0 (n.mirror k v) (-y) ≤ fourPoint ν 0 0 v (-y) + loss ν ρ i D := by
  obtain ⟨β,hβ,hfree⟩ : ∃ β : ℝ, 0 ≤ β ∧ IsFreeBoundaryState β ν := by
    obtain ⟨β,hb,rfl⟩ := hν
    exact ⟨β,hb.1.le,XY.freeState_free hb.1.le⟩
  have he := Charge.mirrorSum_le (Charge.latticeFold n k) hl hβ hfree
    (k := 2) (m := 1) (.inr rfl) (.inl rfl) hv none (some (-y))
  rw [mirrorSum_origin,mirrorSum_origin] at he
  change 2 * (fourPoint ν 0 0 (n.mirror k v) (-y) +
    fourPoint ν 0 0 (n.mirror k v) (n.mirror k (-y))) ≤
    2 * (fourPoint ν 0 0 v (-y) + fourPoint ν 0 0 v (n.mirror k (-y))) at he
  have hn : 0 ≤ fourPoint ν 0 0 (n.mirror k v) (n.mirror k (-y)) := by
    exact hν.H_nonneg _ _ _
  have hp := width_pos hν ρ i
  have ht : fourPoint ν 0 0 v (n.mirror k (-y)) ≤ loss ν ρ i D := by
    refine (local_estimate hν hi (by linarith [norm_nonneg v]) (by linarith [norm_nonneg (n.mirror k (-y))])
      ρ).trans ?_
    exact (mul_le_mul_of_nonneg_left (add_le_add (point_near hν hD hx)
      (point_near hν hD hy)) (by positivity)).trans_eq (by unfold loss; ring)
  linarith only [he,hn,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window
