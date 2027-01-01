module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Boundary.Sensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The Ward test conditions can be verified for a
translated source without changing the center of the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Boundary

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

variable {E B J K D₀ E₀ M n : ℝ} {L a : Point 2 → ℝ} {p : Band.Chart}

structure Room (w : Window) (B E D₀ E₀ M : ℝ) : Prop where
  positive : 0 ≤ M
  field : 1 ≤ w.f
  large : 4*w.f + E ≤ D₀
  slope : Optics.variation B E ≤ D₀
  shift : 2*E ≤ D₀
  order : D₀ ≤ E₀
  slow : 17 * E₀^3 ≤ exp (M/3)

variable {c d : Point 2}

theorem optical (h : Optics.At E s t c) (ht : exp t ≤ E)
    (hr : Room w B E D₀ E₀ M) {y : Point 2} (hy : ‖y‖ ≤ E₀+2) :
    |Single.length t s c y| ≤ M/3 := by
  have he : E ≤ E₀ := (le_mul_of_one_le_left (zero_le_one.trans h.one) one_le_two).trans
    (hr.shift.trans hr.order)
  have hp := zero_lt_one.trans_le (h.one.trans he)
  have hs := (mul_le_of_le_one_right h.pos.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr h.time))).trans (h.upper.trans he)
  have hz : ‖y+c‖ ≤ 4*E₀ := by
    linarith only [norm_add_le y c,h.center,h.one,he,hy]
  have hh := (quadratic_norm _).trans (pow_le_pow_left₀ (norm_nonneg _) hz 2)
  have hh' := mul_le_mul hs hh (quadratic_nonneg _) hp.le
  have hi := le_mul_of_one_le_right hp.le (one_le_pow₀ (n := 2) (h.one.trans he))
  rw [abs_of_nonneg (h.length_nonneg y),← exp_le_exp,Optics.length_value h.pos]
  linarith only [hh',ht,he,hi,hr.slow]

theorem length_smooth (t : ℝ) (hs : 0 < s) (c : Point 2) :
    ContDiff ℝ 1 (Single.length t s c) := by
  have hd : ContDiff ℝ 1 (D s) :=
    contDiff_const.add (contDiff_const.mul
      ((Equator.Quiet.Sphere.smooth_radius.of_le (by simp)).div_const _))
  exact contDiff_const.add ((hd.log fun z => (D_pos hs.le z).ne').comp
    ((contDiff_id.add contDiff_const).const_smul _))

theorem source_smooth (hν : IsFreeBoundaryState betaChi F.ν)
    {W : Point 2 → ℝ} (hW : ContDiff ℝ 1 W) (hl : ContDiff ℝ 1 L) :
    ContDiff ℝ 1 (F.source W L) := by
  refine hW.mul (contDiff_iff_contDiffAt.mpr fun y => ?_)
  exact ((Equator.Quiet.Profile.gain_smooth hν F.t (exp_pos (L y))).of_le
    (by simp)).comp y hl.exp.contDiffAt

theorem regular (hb : Optics.Constants F.ν B) (h : Optics.At E s t c) (ht : exp t ≤ E)
    (hr : Room w B E D₀ E₀ M) (hd : ‖d‖ ≤ E) :
    Equator.Quiet.Profile.Transport.Ward.Regular (B^2) D₀ M
      (Optics.source F w t s c d) (Single.length t s c) := by
  have hW : ContDiff ℝ 1 (Single.window w d) :=
    ((cut_smooth _).of_le (by simp)).comp (contDiff_id.add contDiff_const)
  have hl := length_smooth t h.pos c
  have hf := zero_lt_one.trans_le hr.field
  refine ⟨source_smooth hb.free hW hl,hl,(h.positive hb hf d).range,?_,?_,?_,?_⟩
  · intro x hx
    have he := norm_sub_le (x+d) d
    rw [add_sub_cancel_right] at he
    rw [Optics.source,Frame.source,Single.window,Equator.Quiet.Profile.Insertion.cut_zero hf (by linarith only [he,hd,hr.large,hx]),
      zero_mul]
  · intro x y
    rw [dist_eq_norm]
    exact (h.spatial hb hr.field d x y).trans (mul_le_mul_of_nonneg_right hr.slope (norm_nonneg _))
  · intro x y
    rw [dist_eq_norm]
    exact (h.length_spatial x y).trans (mul_le_mul_of_nonneg_right hr.shift (norm_nonneg _))
  intro x hx
  exact (optical h ht hr (hx.trans (add_le_add hr.order le_rfl))).trans
    (by linarith only [hr.positive])

end Boundary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
