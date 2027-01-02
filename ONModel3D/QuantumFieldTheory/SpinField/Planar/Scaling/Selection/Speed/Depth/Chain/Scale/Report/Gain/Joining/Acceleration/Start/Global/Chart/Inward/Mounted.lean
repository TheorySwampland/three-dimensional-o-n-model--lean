module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward.Shot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward.Append

/-! The inserted wall and its inner endpoint stay in one reserved cell. All newly visible centers have initial scale comparable to the common bottom scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Mixed (Graph)
open Spherical.Atlas (Cell Space)
open Spherical.Projection.Registration (Model)
open Critical (Spacing)
open MeasureTheory
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {M : Model F} {g v : Graph}
    {n : ℕ} {A : Finset (Cell n)} {p : Cell n} {d s r : ℝ} {y : Space}

set_option maxHeartbeats 1200000

open Network.Flow.Room
open Shield.Frontier.Letter.Activation.Route.Trace.Chart (protected_chart)
variable {T : Tuning κ} {ρ : Spacing} {j : ℕ} {i : Fin G.ends.count}
    (hf : Fit G) (ht : Margins G T) (hp : Slot.Placement G (1/3))
    (hρ : ρ.val ≤ 1) (hu : ∃ a : ℤ, ρ.val = G.period^a)
    (hy : ‖y‖ = 1)
local notation "k₀" => Start.Contact.segment G T (Sum.inr i) (0,ρ) j
local notation "z₀" => Subtype.val (Prod.snd (bottom G.ratio (0,ρ) j))

variable (hB : G.ratio.val = F.ratio.val) (he : G.period = F.period)
    (hD : 2*M.guard ≤ G.protect)
local notation "v₀" => shoot G T i ρ j y hy

include hf ht hp hρ hu hB he hD in
theorem shoot_valid (i : Fin G.ends.count) (j : ℕ)
    (hc : dist y p.center + ρ.val ≤ M.radius*d) :
    M.Valid Cell.center d {p} (shoot G T i ρ j y hy) := by
  let v := shoot G T i ρ j y hy
  have hv : Proper G (Start.Contact.segment G T (.inr i) (0,ρ) j) := shoot_proper hf hp hu
  have hi : Inside M v y ρ.val := shoot_inside hf ht hy hB hD
  have hr (l : Fin v.word.1) : QFTInfra.Foundation.radius (v.word.2 l).center ≤ 2 := centered hf ht hρ l
  have h₁ : 0 < M.guard := zero_lt_one.trans_le M.guard_pos
  refine ⟨?_,?_,?_,fun l _ => hr l,fun l => ?_⟩
  · intro l
    obtain ⟨a,ha⟩ := power_first hv.tuned l
    rw [he] at ha
    exact Slot.tuned_of_power F ha
  · rw [← hB]
    exact protected_chart h₁ hD G.ratio_ge hr hv.legal
  · exact Graph.internal_of_bounded hr fun l =>
      (le_add_of_nonneg_left dist_nonneg).trans ((hi l).trans hρ)
  exact ⟨p,Finset.mem_singleton_self _,hi.at_cell hc l⟩

include hf ht hρ

theorem shoot_cluster (l : Fin (v₀).word.1) :
    dist ((v₀).point l) y ≤ 4* z₀ ∧
      (Start.Contact.fraction G T/2)* z₀ ≤ (v₀).initialScale l := by
  have hh := Start.Contact.segment_bounds hf T (.inr i) (0,ρ) j l
  have he := Atlas.chart_short y ((k₀).2 l).center 0
  have hu' := Atlas.unit_lower (K := 1) ((k₀).2 l).center (by
    simpa only [mul_one] using centered hf ht hρ l)
  rw [Atlas.chart_zero hy] at he
  refine ⟨he.trans hh.1,?_⟩
  change _ ≤ Atlas.unit ((k₀).2 l).center * ((k₀).2 l).first
  rw [div_eq_inv_mul,mul_assoc]
  norm_num at hu'
  rw [one_div] at hu'
  exact mul_le_mul hu' hh.2
    (mul_pos (Start.Contact.fraction_pos ..) (bottom G.ratio (0,ρ) j).2.property).le
    (Atlas.unit_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward
end
