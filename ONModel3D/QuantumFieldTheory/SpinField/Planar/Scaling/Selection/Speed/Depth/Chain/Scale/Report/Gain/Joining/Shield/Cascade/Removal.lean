module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window.Dilate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Quadratic

/-! The low radial modes can be removed using bounded exterior observations. The required decay exponent may be selected before the annuli. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade

open Critical NonGaussian Filter MeasureTheory
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
local notation "Φ" => Field 2
open Equator.Rigid (normalizedKernel normalizedLaw)
open Letter.Packet.Field
open Letter.Packet.Field.Annulus (Local Prediction)
open Letter.Packet.Field.Plane (remote scales)
open Recovery.Layer.Match.Sphere (unit)
open Network.Height
open Network.Flow (radial)
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius flow)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {r R : Spacing} {X Y : Φ → ℝ} {p n : ℕ}
local notation "step" => radial (normalizedKernel Q) Δ 2
local notation "Tags" => Window.readings (remote 0 unit)

open Network.Flow.Cut (Removal removal_of_diagonal)
open Stress.Multiple.Expansion (modes orthogonal_decay)

theorem dense (s : Radial.System Q Δ) : DenseRange (Window.outer s) := by
  let V := LinearMap.range (Window.outer s)
  change Dense (V : Set (space Q Δ))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  exact eq_bot_iff.mpr fun x hx => (Window.outer_separates s) x Submodule.mem_top
    (fun i => (Submodule.mem_orthogonal V x).mp hx _ ⟨i,rfl⟩)

theorem remove (s : Radial.System Q Δ) (p : ℕ) :
    Removal step (Window.outer s) ((2:ℝ)⁻¹ ^ p) (fun _ => True) := by
  let d : ℝ := p+1
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  have ht : UnitRadius (2:ℝ)⁻¹ := ⟨by norm_num,by norm_num⟩
  have := s.finite d
  let m := modes hc hb (s.finite d)
  refine removal_of_diagonal m.basis (w := fun i => (2:ℝ)⁻¹ ^ m.degree i)
    (fun i => m.law i _ ht) (fun _ hx => orthogonal_decay hc hb
      (show 0 ≤ d by unfold d; positivity) ht hx) (Real.rpow_nonneg ht.1.le _) ?_ ?_
  · rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_gt ht.1 (by norm_num) (lt_add_one _)
  intro i
  change _ ∈ closure (Window.outer s '' Set.univ)
  rw [Set.image_univ]
  exact dense s _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
