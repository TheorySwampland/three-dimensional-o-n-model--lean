module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Shape.Radius
public import UniqueCFT.Entropy.SweepRoot
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Polar graphs of arbitrary continuous profiles. The positive lower
cutoff makes the choice of direction at zero irrelevant. Increasing the
common radius strictly contains the previous closed graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Shape

open Filter Metric Real Set
open scoped Topology

variable {a b α β c d r s t h B C K L ε : ℝ} {z : ℂ}

open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)

variable {f g u : C(Circle, ℝ)}

theorem continuousAt_direction (hz : z ≠ 0) : ContinuousAt direction z := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  have he : ContinuousAt (fun x : ℂ => x / (‖x‖:ℂ)) z :=
    continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
      (by exact_mod_cast norm_ne_zero_iff.mpr hz)
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hz] with x hx
  change (direction x:ℂ) = _
  exact (eq_div_iff_mul_eq (by exact_mod_cast norm_ne_zero_iff.mpr hx : (‖x‖:ℂ) ≠ 0)).mpr
    ((mul_comm ..).trans (norm_mul_direction x))

def region (a b r : ℝ) (f : C(Circle, ℝ)) : Set ℂ :=
  {z | angle z < clip a b (r + f (direction z))}

/-- All boundary angles stay within the chosen interval. -/
def Fits (a b r : ℝ) (f : C(Circle, ℝ)) : Prop := ∀ p, r + f p ∈ Icc a b

theorem Fits.mem (h : Fits a b r f) :
    z ∈ region a b r f ↔ angle z < r + f (direction z) := by
  rw [region,mem_ofPred_eq,clip_eq (h _)]

theorem Zone.open_region (w : Zone a b) (r : ℝ) (f : C(Circle, ℝ)) :
    IsOpen (region a b r f) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  by_cases hn : z = 0
  · have h : angle z < a := by rw [hn,angle_zero]; exact w.pos
    exact mem_of_superset (continuous_angle.continuousAt.eventually_lt_const h)
      fun x hx => hx.trans_le (w.clip_mem _).1
  have ht := f.continuous.continuousAt.comp (continuousAt_direction hn)
  have hc := (continuous_clip a b).continuousAt.comp (ht.const_add r)
  exact continuous_angle.continuousAt.eventually_lt hc hz

theorem Zone.region_subset (w : Zone a b) (r : ℝ) (f : C(Circle, ℝ)) :
    region a b r f ⊆ ball 0 (radius b) := by
  intro z hz
  rw [mem_ball_zero_iff,← angle_lt_iff (w.inside (right_mem_Icc.mpr w.lt.le))]
  exact lt_of_lt_of_le hz (w.clip_mem _).2

theorem Zone.bounded_region (w : Zone a b) (r : ℝ) (f : C(Circle, ℝ)) :
    Bornology.IsBounded (region a b r f) := isBounded_ball.subset (w.region_subset r f)

theorem region_mono (h : ∀ p, r + f p ≤ s + g p) : region a b r f ⊆ region a b s g :=
  fun z hz => lt_of_lt_of_le hz (clip_mono a b (h (direction z)))

theorem region_zero (w : Zone a b) (hr : r ∈ Icc a b) :
    region a b r 0 = ball 0 (radius r) := by
  have hf : Fits a b r 0 := fun p => by simpa using hr
  ext z
  rw [hf.mem,ContinuousMap.zero_apply,add_zero,mem_ball_zero_iff,angle_lt_iff (w.inside hr)]

theorem Fits.closed_le (w : Zone a b) (h : Fits a b r f) (hz : z ∈ closure (region a b r f)) :
    angle z ≤ r + f (direction z) := by
  by_cases hn : z = 0
  · rw [hn,angle_zero]
    exact w.pos.le.trans (h _).1
  let A := region a b r f
  have : (𝓝[A] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  have ht := f.continuous.continuousAt.comp (continuousAt_direction hn)
  refine le_of_tendsto_of_tendsto (continuous_angle.continuousAt.continuousWithinAt
    (s := A)) ((ht.const_add r).continuousWithinAt (s := A)) ?_
  exact eventually_mem_nhdsWithin.mono fun y hy => (h.mem.mp hy).le

theorem closure_region (w : Zone a b) (hr : Fits a b r f) (hs : Fits a b s f) (h : r < s) :
    closure (region a b r f) ⊆ region a b s f :=
  fun _ hz => hs.mem.mpr ((hr.closed_le w hz).trans_lt (add_lt_add_left h _))

theorem Room.fit (w : Room a b α β) (f : C(Circle, ℝ)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r ∈ Ioo α β, ∀ d ∈ Icc (0:ℝ) h, Fits a b (r+d) (h • f) := by
  have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := hi.mul_const (1+‖f‖)
  rw [zero_mul] at ht
  filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const (sub_pos.mpr w.lower),
    ht.eventually_lt_const (sub_pos.mpr w.upper)] with h hh hd hu
  intro r hr d hs p
  have hp : |f p| ≤ ‖f‖ := f.norm_coe_le_norm p
  have h₀ : 0 < h := hh
  change r+d+h*f p ∈ Icc a b
  exact ⟨by linarith only [hd,hr.1,hs.1,h₀,mul_le_mul_of_nonneg_left (abs_le.mp hp).1 h₀.le],
    by linarith only [hu,hr.2,hs.2,mul_le_mul_of_nonneg_left (abs_le.mp hp).2 h₀.le]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Shape
