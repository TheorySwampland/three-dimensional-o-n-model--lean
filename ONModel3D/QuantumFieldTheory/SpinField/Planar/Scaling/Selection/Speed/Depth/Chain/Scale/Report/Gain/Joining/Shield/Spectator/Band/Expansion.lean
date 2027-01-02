module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Edge

/-! Give every observed normal kernel its true Taylor rows and take a single positive radius over all finite pin addresses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Filter Finset
open Acceleration.Start.Transfer
open scoped Classical Topology NNReal

variable {V W Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → V} {g : ℝ → W} {h : ℝ → Y} {C : V →L[ℝ] W →L[ℝ] Y}
    {K L s : ℝ} {ρ : ℝ≥0}

open Network Network.Flow
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {u r b : ℝ}
    {η θ : Wide} {a : ℝ → Kernel}

def rowGerm (hK : 1 ≤ K) (hρ : 0 < ρ) (h : ∀ t, Normal (a t))
    (e : Bulk.Expansion a K ρ 0) : Germ K (fun t => bundle (h t)) := by
  refine ⟨hK,fun n => bundle (e.normal n),e.bound,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0 < (ρ:ℝ) from hρ)] with t ht
  have hs : HasSum (fun n => t ^ n • e.z n) (a t) := by
    simpa only [zero_add] using e.sum t (by simpa only [Metric.mem_ball,dist_zero_right] using ht)
  rw [HasSum,tendsto_subtype_rng]
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower]
  exact hs

namespace Germ

def Room (e : Germ K f) (ρ : ℝ≥0) :=
  ∀ t : ℝ, ‖t‖ < (ρ:ℝ) → HasSum (fun n => t^n • e.z n) (f t)

theorem together {I : Type} [Finite I] {f : I → ℝ → V} (e : ∀ i, Germ K (f i)) :
    ∃ ρ > (0:ℝ≥0), ∀ i, (e i).Room ρ := by
  have he := Filter.eventually_all.mpr fun i => (e i).sum
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨⟨r,hr.le⟩,hr,fun i t ht => hh (by rwa [dist_zero_right]) i⟩

def expansion (e : Germ K a) (h : ∀ t, Normal (a t)) (he : e.Room ρ) :
    Bulk.Expansion a K ρ 0 := by
  have hS (t : ℝ) : Supported (fun _ _ => True) (a t) := by
    intro p g hg
    rw [show g = 0 from Table.ext fun z => hg z trivial,map_zero]
    rfl
  have hh := coefficient e.represented (.of_forall h) (.of_forall hS)
  simp only [coeff] at hh
  exact ⟨e.z,e.bound,fun n => (hh n).1,fun n => (hh n).2,fun t ht =>
    by simpa only [zero_add] using he t ht⟩

def input (e : Germ K a) (h : ∀ t, Law F T u r b η θ (a t)) (he : e.Room ρ) :
    Input F T u r b η θ K ρ 0 :=
  ⟨a,h,e.expansion (fun t => (h t).normal) he⟩

theorem input_coeff (e : Germ K a) (h : ∀ t, Law F T u r b η θ (a t)) (he : e.Room ρ)
    (n : ℕ) : (e.input h he).expansion.z n = e.z n := rfl

end Germ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
