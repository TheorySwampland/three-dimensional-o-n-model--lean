module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.GuardPrice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Large
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An arbitrary central reading and a scalar at a blank endpoint have integrable joint decay. -/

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

theorem blank (hν : IsFreeBoundaryState betaChi ν) (B A N : ℝ) (hc : 1 ≤ C)
    (hε : ε ∈ Ioc (0:ℝ) (1/1000)) :
    ∃ T ≥ (1:ℝ), ∀ {F : Frame}, F.ν = ν → T ≤ exp F.t →
      ∀ {R}, T ≤ R → ∀ {z f X Y H}, Guarded F R z f X Y B C H (R^(2*ε)) A N ε →
        |F.mean f (X * shift z Y)| ≤ R^(-(13/4:ℝ)) := by
  obtain ⟨E,_,T,hT,he⟩ := large hν B hc
  obtain ⟨U,hu⟩ := eventually_atTop.mp (add_bounds
    (show 2*ε+(-4+3*ε) < -(13/4:ℝ) by linarith only [hε.2])
    (show 2*ε+(-3+2*ε)+(-(1/2:ℝ)) < -(13/4:ℝ) by linarith only [hε.2])
    (Remove.cost A C N ε) E)
  refine ⟨max T U,hT.trans (le_max_left ..),?_⟩
  intro F hF ht R hr z f X Y H h
  have hp := zero_lt_one.trans_le h.toCore.big
  have hb := he hF ((le_max_left ..).trans ht) ((le_max_left ..).trans hr) h.toCore
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans h.enlarge)).trans
    ((add_le_add le_rfl hb).trans (le_trans ?_ (hu R ((le_max_right ..).trans hr))))
  rw [rpow_add hp (2*ε) (-4+3*ε),rpow_add hp (2*ε+(-3+2*ε)),rpow_add hp (2*ε) (-3+2*ε)]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
