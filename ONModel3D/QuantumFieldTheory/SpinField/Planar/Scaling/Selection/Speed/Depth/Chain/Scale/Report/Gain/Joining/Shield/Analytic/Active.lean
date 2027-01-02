module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Analytic.Assignment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reassemble the assigned words in the original marked measure. The reciprocal occupied power disappears before passing to the analytic disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy.Disk

open Filter Finset Metric Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Scalar (Hull embed embed_norm)
open Acceleration.Support (Space Fiber)
open scoped Classical Topology

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x y : ℝ → E} {s C K : ℝ}

set_option maxHeartbeats 1000000

open Translation (Tilt)
open Translation.Interior.Leading (peel)
open Activation.Record (row unmarkedGraph wordSlope wordCharge wordCost singleRow)
open Shield.Zoom (Columns)
open Real (exp)
open Acceleration.Support (unit)

variable {A I Z κ : Type} [Fintype A] [MeasurableSpace A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {F : Frame κ} {η θ a : Wide} {u r B C₁ K₁ : ℝ}
    (T : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r T.zone η θ B C₁ K₁)
    (ha : η.val < a.val) (hb : a.val < θ.val)
    (d : Record.Crops (record P) tracked (Label.start z,∅,unit F u r T.zone))
    {Y W U : Finset Site} {D R t : ℝ}

local notation "D₀" => Record.tighten (record P) ha hb

variable [Nonempty A] (hu : U ⊆ T.zone) (hw : W ⊆ T.zone)

local notation "L₀" => growth T b₀ P ha hb
local notation "v₀" => basis T b₀ z P ha hb

def source (U W : Finset Site) (t : ℝ) :=
  ∑ Y ∈ (U ∩ W).powerset, ∑ w : ↥Y → A,
    wordCharge (wordSlope T t) Y w • peel (v₀ W Y w) W.card t

local notation "X₀" => source T b₀ z P ha hb U W

include hu hw d

theorem formula (ht : L₀ * |t| ≤ 1/2) (hn : t ≠ 0) :
    (t^W.card)⁻¹ • unmarkedGraph T b₀ z P ha hb U t W =
      N.reindex forget measurable_forget (X₀ t) := by
  have hh : HasSum (fun j => t^j • row T b₀ z P ha hb U t W j)
      (t^W.card • X₀ t) := by
    have hf := hasSum_sum (s := (U ∩ W).powerset) fun Y hY =>
      hasSum_sum (s := univ) fun (w : ↥Y → A) _ => (response T b₀ z P ha hb d hw
        ((mem_powerset.mp hY).trans inter_subset_right) w ht).const_smul
          (wordCharge (wordSlope T t) Y w)
    rw [source,smul_sum]
    simp only [smul_sum,smul_comm (t^W.card)]
    refine hf.congr_fun fun j => ?_
    rw [row,Record.assigned_activation T b₀ I z P ha hb d hu hw]
    simp only [smul_sum,smul_comm (t^j),basis]
  rw [unmarkedGraph,hh.tsum_eq,map_smul,inv_smul_smul₀ (pow_ne_zero _ hn)]

theorem active (hT : T.Disk R D) (hs : 0 < s) (hs' : s ≤ R) (ht : s*L₀ ≤ 1/2) :
    Admits s (2*exp θ.val * (letterRate A D*L₀)^W.card)
      (fun t => (t^W.card)⁻¹ • unmarkedGraph T b₀ z P ha hb U t W) := by
  have hl := zero_le_one.trans (growth_one T b₀ P ha hb)
  have hx : Admits s (letterRate A D ^ W.card * (2*(exp θ.val * L₀^W.card))) X₀ :=
    family hT hs' U W (fun Y w => peel (v₀ W Y w) W.card) (by positivity)
      (fun _ hY w => continued T b₀ z P ha hb d hw hY w hs ht)
  refine ((hx.linear (N.reindex forget measurable_forget) (N.norm_reindex_le _ _)).mono
    le_rfl (le_of_eq (by rw [mul_pow]; ring))).congr ?_
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:ℝ) hs),self_mem_nhdsWithin] with y hy hn
  refine (formula T b₀ z P ha hb d hu hw ?_ hn).symm
  rw [mul_comm,← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hy).le hl).trans ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy.Disk
end
