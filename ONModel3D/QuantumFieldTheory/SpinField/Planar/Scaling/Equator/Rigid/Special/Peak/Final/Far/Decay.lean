module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Blank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Subtract the disconnected contribution at the first, punctured sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source Source.Tail
open Price (Paid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {z : Site}
    {f g : Point 2 → ℝ} {X Y : Observable}
    {A B C D H J K L M N P R T U a b d k p q s u v w ε : ℝ}

open Source.Insertion (cov)

def Decay (ν : ProbabilityMeasure (SpinConfiguration 2)) (B A C N ε T : ℝ) :=
  ∀ {F : Frame}, F.ν = ν → T ≤ exp F.t →
    ∀ {R}, T ≤ R → ∀ {z f X Y H}, Guarded F R z f X Y B C H (R^(2*ε)) A N ε →
      |cov F f X (shift z Y)| ≤ R^(-(16/5:ℝ))

theorem decay (hν : IsFreeBoundaryState betaChi ν) (B A N : ℝ) (hc : 1 ≤ C)
    (hε : ε ∈ Ioc (0:ℝ) (1/1000)) :
    ∃ T ≥ (1:ℝ), Decay ν B A C N ε T := by
  obtain ⟨T,ht,he⟩ := blank hν B A N hc hε
  obtain ⟨U,hu⟩ := eventually_atTop.mp (add_bounds
    (show -(13/4:ℝ) < -(16/5:ℝ) by norm_num)
    (show 2*ε+(-(13/4:ℝ)) < -(16/5:ℝ) by linarith only [hε.2]) 1 1)
  refine ⟨max T U,ht.trans (le_max_left ..),?_⟩
  intro F hF ht' R hr z f X Y H h
  have hv := h.toCore.big
  have hg : Guarded F R z f 1 Y B C H (R^(2*ε)) A N ε :=
    {h with charged := Remove.Charged.unit F f z R (one_le_rpow hv (mul_nonneg (by norm_num) hε.1.le))}
  have hj := he hF ((le_max_left ..).trans ht') ((le_max_left ..).trans hr) h
  have hk := he hF ((le_max_left ..).trans ht') ((le_max_left ..).trans hr) hg
  rw [one_mul] at hk
  have hm := Frame.paid_mean h.law h.placement.smooth.1 h.source.toCompactSource
    h.source.nonneg h.charged.here
  have hh := hu R ((le_max_right ..).trans hr)
  rw [one_mul,one_mul,rpow_add (zero_lt_one.trans_le hv)] at hh
  rw [cov]
  refine (abs_sub ..).trans ((add_le_add hj ?_).trans hh)
  rw [abs_mul]
  exact mul_le_mul hm hk (abs_nonneg _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
