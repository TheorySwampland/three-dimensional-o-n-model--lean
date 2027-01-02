module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Joint.Move
import Mathlib.Tactic.Linarith

/-! Project one smooth leg against the clipped exterior test. The error is
uniform over the later bounded approximants of all other legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter Finset
open QFTInfra.Foundation (Point Config)
open Critical.Interaction (Kernel UnitTwoPoint radius)
open Network.Diagram (radius_triangle radius_distance_comm)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Strong.Magnetic (info info_le info_mono)
open Letter.Packet.Field.Annulus (band within beyond pair)
open Chain.Scale.Report.Gain.Joining
open Meet.Marker (Second word mix)
open Meet.Calibration (normalized enlarge)
open Product (Markov Placement physical)
open scoped Topology Classical

variable {μ : FieldLaw 2} {δ C L B σ ℓ : ℝ} {K : Kernel 2} {G : Reference.Source}
    {A I : Type} [Fintype A] [Fintype I] [DecidableEq I] {W : Reader (A × Tag.Bits)}
    {m g : ℕ} {a : I → Signal.Mark} {z : I → Point 2} {D u : I → ℝ}
    {i j : I} {S : Finset I} {ψ : RealTest} {Q : FieldLaw 2}

variable (s : Spherical.Data μ K δ) (hg : Reference.Generates G μ)
    (h : Placement m g a z unit)

include s hg in
theorem joint_step (hu : UnitTwoPoint K δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hψ : Pack.Probe Q ψ) (hp : ∀ r : Spacing, r.val ≤ 1 → Placement m g a z r)
    (hD : ∀ i, 0 < D i ∧ D i ≤ C * scale m g (a i))
    (hh : ∀ i, (Real.sqrt (u i))⁻¹ ≤ C*(D i)^δ)
    (hC : 1 ≤ C) (hc : Close μ W δ ψ ℓ σ L) (hL : 0 ≤ L)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (hm : Markov μ)
    (hb : Product.Priced μ W δ ℓ m g C B) :
    Step μ.toMeasure (bounded μ W δ ℓ m g a z D) (ordinary ψ δ a z D) := by
  intro S i hi t
  let F := ordinary ψ δ a z D
  let H := fixed F (insert i S) t
  let U := fun k => shadow μ (F i k) (center (a i)) (scale m g (a i))
  have h₀ : Placement m g a z unit := hp unit le_rfl
  have h₁ : Powers μ.toMeasure H := fixed_powers s _ _ _ _ _ _
  have h₂ (k) : Powers μ.toMeasure (F i k) := smooth_powers s _ _ _ _ _
  have h₃ := moving_second hb hp hD hh S
  have h₄ := moving_pair hb hp hD hh hi
  have hl := zero_le_one.trans hC
  refine replace (U := U) h₁ h₂ (fun n => bounded_mem μ W δ ℓ m g a z D i n)
    (fun k => shadow_mem (h₂ k).mem) h₃ h₄ (by positivity) (by positivity)
    (by positivity : 0 ≤ C*L+2560*C) hσ
    (point_accuracy s hg h₀ hu hd hd' hψ hD hC hc hL hσ hσ' i) ?_ ?_
  · exact fun k => extra_smooth s (h₁.power k) hψ (z i) (a i).2.2 (hD i).1 hd'
  intro k n T hT
  have hv := cut_second h₁.1 hT.le (h₃ n) (by positivity)
  have hr : 0 < scale m g (a i) := (by norm_num : (0:ℝ) < 64).trans_le (h₀.large i)
  exact pair (hm _ _ hr) (ordinary_local h₀ hψ δ D i k)
    ((keep_measurable (fixed_exterior h₀ hψ δ D t i S) T).mul
      (moving_exterior h₀ μ W δ ℓ D n hi)) (h₂ k).mem hv.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
