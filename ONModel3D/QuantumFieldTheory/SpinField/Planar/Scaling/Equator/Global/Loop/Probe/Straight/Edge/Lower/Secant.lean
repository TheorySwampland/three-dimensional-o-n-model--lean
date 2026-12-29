module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Upper.Drop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Lower.Moment
public import UniqueCFT.Entropy.Inner.Polygon.Contain

/-! The short side of the polygon contains a tube with the same cap.
Its angular deficit is bounded by the secant of that tube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M q t L A δ C v : ℝ} {n k : ℕ}

open TwoSided

theorem cap_le_drop (hs : StripEntropy S M) (hn : 2 ≤ n) (ht : exp t < q)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 (turn n / 2)) :
    capDrop S (exp t) (side n q (exp t) / exp t) θ ≤ drop S n q t θ := by
  have hθ' : θ ∈ Ioo 0 π :=
    ⟨hθ.1,hθ.2.trans_le ((half_le_self (turn_half hn).1.le).trans
      ((turn_half hn).2.trans (half_le_self pi_pos.le)))⟩
  rw [capDrop,drop,← rootCost_tube hs.submod hs.site (exp_pos _) hθ',
    div_mul_cancel₀ _ (exp_pos _).ne']
  exact sub_le_sub_left (rootCost_antitone hs.submod hs.site (window_tube _ _ _).measurable
    (open_rounded _ _ _).measurableSet
    (tube_subset_rounded (by omega : 0 < n) (side_nonneg hn ht.le) _) _) _

theorem arm_bounds (hs : StripEntropy S M) (hv : 0 < v) (t : ℝ) :
    arm S v t ∈ Icc 0 (exp t * contactRate S (exp t)) := by
  have ha : ArmLaw (relativeContact S (exp t) (fun _ => 1)) (straightLog S t) :=
    relative_armLaw hs (exp_pos t) unitMask (angleMask_add _ _)
  have hb := (ha.ratio_le_slope hv).trans ha.slope_bound
  have hc := ha.limit_nonneg hv.le
  rw [armLimit_one hs (exp_pos t) hv.le] at hb hc
  rw [arm,Tube.arm,mul_comm (exp t) v]
  exact ⟨div_nonneg hc hv.le,hb⟩

theorem remainder_le (hs : StripEntropy S M) (hf : FlipInvariant S)
    (hv : 0 < v) (t : ℝ) : profileRemainder S (exp t) (fun _ => 1) v ≤ arm S v t := by
  let R := profileRemainder S (exp t) (fun _ => 1)
  have hh : ContinuousOn R (Icc 0 v) := fun _ hx =>
    (profileRemainder_continuousAt hs hf (exp_pos t) unitMask hx.1).continuousWithinAt
  have hi : IntegrableOn R (Ico 0 v) :=
    (hh.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have hu : IntegrableOn (fun _ => R v) (Ico 0 v) := integrableOn_const measure_Ico_lt_top.ne
  have hm := setIntegral_mono_on hu
    hi measurableSet_Ico (fun u hu => profileRemainder_antitone hs hf (exp_pos _) unitMask
      hu.1 hv.le hu.2.le)
  rw [setIntegral_const,volume_real_Ico,sub_zero,max_eq_left hv.le,smul_eq_mul] at hm
  rw [arm,Tube.arm,mul_comm (exp t) v,← armLimit_one hs (exp_pos t) hv.le,
    le_div_iff₀ hv,mul_comm]
  rw [←show _ = (∫ u in Ico 0 v, R u) from armLimit_profile hs hf (exp_pos t) unitMask hv.le] at hm
  exact hm

theorem cap_mass (hs : StripEntropy S M) (hf : FlipInvariant S) (v t : ℝ) :
    (∫ θ in Ioo 0 (π/2), capProfile S (exp t) v θ) =
      straightLog S t - profileRemainder S (exp t) (fun _ => 1) v := by
  have hc : IntegrableOn (capProfile S (exp t) v) (Ioo 0 (π/2)) := by
    simpa only [one_mul] using integrable_capProfile hs.site unitMask (exp t) v
  have hh : IntegrableOn (fullProfile S (exp t)) (Ioo 0 (π/2)) := by
    simpa only [one_mul] using integrable_fullProfile hs.site unitMask (exp t)
  simp only [profileRemainder,one_mul,integral_sub hh hc,fullProfile_mass hs hf (exp_pos _),
    straightLog,sub_sub_cancel]

theorem negative_flow (hs : StripEntropy S M) (hf : FlipInvariant S)
    (hx : 0 ≤ Tube.reading S t) (hn : 2 ≤ n) (ht : exp t < q)
    (hv : 0 < v) (hle : v ≤ side n q (exp t) / exp t) :
    -flow S n q t ≤ 8 * arm S v t + 8 * (n:ℝ)^(1/4:ℝ) * moment S t := by
  let u := side n q (exp t) / exp t
  have hu : 0 < u := hv.trans_le hle
  have hi : IntegrableOn (fullProfile S (exp t)) (Ioo 0 (π/2)) := by
    simpa only [one_mul] using integrable_fullProfile hs.site unitMask (exp t)
  have hw : IntegrableOn (fun θ => min (θ ^ (1/4 : ℝ)) 1 * fullProfile S (exp t) θ)
      (Ioo 0 (π/2)) := by
    refine hi.bdd_mul (f := fun θ => min (θ ^ (1/4 : ℝ)) 1) (c := 1)
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    rw [Real.norm_of_nonneg (le_min (rpow_nonneg hθ.1.le _) zero_le_one)]
    exact min_le_right _ _
  have hl := arc_lower hs hn (by norm_num : (1/4:ℝ) ∈ Ioc (0:ℝ) 1)
    (exp_pos t) hu.le hw (integrable_drop hs n q t _) (drop_reflect hf n q t)
    (fun _ hθ => cap_le_drop hs hn ht hθ)
  rw [cap_mass hs hf] at hl
  have hm := (remainder_le hs hf hu t).trans (arm_anti hs hv hle t)
  have hd := sideFactor_bounds hn
  have hg : 0 ≤ sideFactor n := (by norm_num : (0:ℝ) ≤ 3).trans hd.1
  have hp := (arm_bounds hs hv t).1
  change 0 ≤ pairLog S t at hx
  unfold flow moment
  unfold drop at hl
  linarith only [hl,mul_le_mul_of_nonneg_left hm hg,mul_le_mul_of_nonneg_right hd.2 hp,
    mul_nonneg hg hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge
end
