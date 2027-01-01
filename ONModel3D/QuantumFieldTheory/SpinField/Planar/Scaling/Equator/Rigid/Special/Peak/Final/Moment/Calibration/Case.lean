module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Factor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the two readings at one endpoint. Only the exterior regime calls the asymmetric transfer estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Asymmetric (Decay vacuum)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}
open Source.Cloud (leg)
open Source.Insertion (cov)
variable {r T U V X L : ℝ}
open Equator.Quiet.Profile.Price (Paid)
variable {b W k n : ℝ} {S : Shell F.ν B G}

theorem at_mark (h : Fee.Stage F S w M a q p D l b U δ)
    (hf : PositiveSource f B) (hh : 1 ≤ H) (hc : |F.correction 1 z ω| ≤ H*a) (hv : v ∈ Icc l w.u)
    (hd : Decay S.σ A c f) (ha : 1 ≤ A)
    (hk : 10^10 ≤ ‖F.position z‖) (h₁ : ‖F.position z‖ ≤ 4*w.L)
    (ht : 1 ≤ T) (hl : Fee.bound S b A ≤ T*A)
    (hw : 10^10 ≤ W) (hg : ∀ r ≥ W, G.cost*10^33 ≤ r^δ)
    (hK : 1 ≤ K) (hC : 1 ≤ C) (hδ : δ ∈ Ioc (0:ℝ) (1/100))
    (he : K*A^C*depth c ≤ ‖F.position z‖ →
      |cov F f (F.point 0) (leg F a v z f ω)| ≤
        K*A^C*H*(depth c)^(1+10*δ)*‖F.position z‖^(-4-8*δ)) :
    ‖F.position z‖*(depth c)^(-(17/4:ℝ))*|cov F f (F.point 0) (leg F a v z f ω)| ≤
      fee S b U δ T W*K^2*A^(4+2*C)*H*radial (depth c) (depth (F.position z-c))
        ‖F.position z‖ δ := by
  have hu : 1 ≤ fee S b U δ T W := le_max_left ..
  have hA := zero_lt_one.trans_le ha
  have hD : 1 ≤ depth c := le_add_of_nonneg_right (norm_nonneg _)
  have hE : 1 ≤ depth (F.position z-c) := le_add_of_nonneg_right (norm_nonneg _)
  have hR : 1 ≤ ‖F.position z‖ := le_trans (by norm_num) hk
  have hV := one_le_mul_of_one_le_of_one_le hK (one_le_rpow ha (zero_le_one.trans hC))
  obtain ⟨hy,hz⟩ := amount hu hK hC ha
  rcases le_total (K*A^C*depth c) ‖F.position z‖ with hs|hs
  · have hr : 0 ≤ radial (depth c) (depth (F.position z-c)) ‖F.position z‖ δ := by
      unfold radial
      exact mul_nonneg (rpow_nonneg (zero_le_one.trans hD) _)
        (rpow_nonneg (zero_le_one.trans (le_min hR hE)) _)
    exact (far hD hE hR hδ hV (zero_le_one.trans hh) (he hs)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy (zero_le_one.trans hh)) hr)
  rw [← hz]
  exact close hD hE hR hδ hV (mul_nonneg (zero_le_one.trans hu) (by positivity))
    (zero_le_one.trans hh) (abs_nonneg _) hs (local_cov h hf hh hc hv hd ha hk h₁ ht hl hw hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
