module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Local.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Single-hole restoration with a linear dependence on the local field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Insertion.Frame
open Equator.Quiet.Profile.Price (Paid Packing Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Rigid.Special.Source.Distant (Dose trial)
open Rigid.Special.Source.Insertion (mean_sub)
open Frame.Shell (δ)

namespace Sparse

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {S : Shell F.ν B g} {p p' : Hole}


theorem restore (h : F.Near S C a q x l u v r 1 G f ω)
    (hB : 1 ≤ B) (hd : d ∈ Ioc (0:ℝ) 1)
    (hu : w ∈ Icc l (S.μ*r))
    (hv : ∀ y, dist y (F.position z) ≤ 4 → f y ≤ d)
    (hh : ∀ y, dist y (F.position z) ≤ 1 →
      |f y - f (F.position z)| ≤ d * dist y (F.position z)^S.σ) :
    Paid (F.region z (δ*r)) (F.site f)
      (F.insert w z f ω - F.mask (S.μ*r) z f (shift z F.A))
      (d * (F.changeCost S.P S.T C S.K 1 S.σ a q x (δ*r) (S.μ*r) +
        B*S.P.magnetic*|F.correction (S.μ*r) z ω| * (δ*r)^(-(3/4:ℝ)))) := by
  have hm := mul_le_mul_of_nonneg_right S.fraction.2 h.radius.1.le
  have he : 34*(S.μ*r) ≤ 1 := by unfold δ at hm; linarith only [hm,h.radius.2]
  obtain ⟨j,hj,hg⟩ := trial hB h.source hd hv hh he
  have hp := h.ready.positive
  have hb := h.ready.extend (hu.1.trans (hu.2.trans hm)) (by linarith only [h.gap.2])
  have ha := h.ready.extend hu.1 (by linarith only [h.gap.2,hu.2,hm])
  have ht := hj.sum (h.chain.slice hu.1 (h.range.2.trans h.radius.2)) ha hu.2
    (show S.T.margin*(S.μ*r) ≤ δ*r by rw [← mul_assoc,S.ratio])
    (by linarith only [h.gap.2]) (by linarith only [h.gap.2]) S.holder h.slow
    h.time (h.inner.trans hu.1) (h.smooth.trans (pow_le_pow_left₀ hp.le hu.1 2))
    S.edge S.edge_pos zero_le_one hg ω
  have hf : |f (F.position z)| ≤ d*B := by
    rw [abs_of_nonneg (h.source.range _).1]
    exact (hv _ (by simp)).trans (le_mul_of_one_le_right hd.1.le hB)

  have hx := hb.paid_magnetic h.source z
  have hd' : |F.correction (S.μ*r) z ω * f (F.position z)| ≤
      |F.correction (S.μ*r) z ω| *(d*B) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hf (abs_nonneg _)
  have ht' := ht.add (((hx.smul _).neg).mono (mul_le_mul_of_nonneg_right hd' hx.nonneg))
  have eq : F.insert w z f ω - F.insert (S.μ*r) z f ω +
      -((F.correction (S.μ*r) z ω * f (F.position z)) • F.point (F.position z)) =
      F.insert w z f ω - F.mask (S.μ*r) z f (shift z F.A) := by
    rw [Frame.insert_mask F (S.μ*r)]; abel
  rw [eq] at ht'
  exact ht'.mono (le_of_eq (by unfold Frame.changeCost; ring))

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
