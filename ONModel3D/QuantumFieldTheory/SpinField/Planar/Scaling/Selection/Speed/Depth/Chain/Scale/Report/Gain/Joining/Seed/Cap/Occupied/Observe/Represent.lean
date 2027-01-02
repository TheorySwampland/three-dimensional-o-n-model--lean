module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Algebra
import Mathlib.Tactic.Linarith

/-! Represent the measured exterior table by an ordinary bilinear form on marked states. Each slot respects every exterior equality in the raw kernel, independently of the other slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Mixed.Terminal (Same)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Patch (union)
open Spherical.Projection.Registration.Patch.Cut (OpenAt)
open Spherical.Pressure.Convolution (project)
open QFTInfra.Foundation (Point)
open Lens (View)
open scoped Classical

variable {κ : Type} {F : Frame κ} {c : Point 2} {r U s q ζ B : ℝ}
    {v : View F c r} {M : Model F} {J g u : Graph} {hζ : 0 < ζ}

def vertex (M : Model F) (s : ℝ) (g : Graph) := project M s (M.raw s g)

theorem vertex_mul (M : Model F) (s : ℝ) (g f : Graph) :
    vertex M s g * vertex M s f = vertex M s (union g f) := by
  rw [vertex,vertex,← Pressure.Convolution.project_product,Pressure.Convolution.combine_raw]
  rfl

theorem open_original {b : Bool} (h : Admitted v M U b J g) :
    OpenAt M v.axis g := by
  intro i
  linarith only [h.1.clear i,dist_nonneg (x := g.point i) (y := -v.axis)]

variable [Fintype κ] {b : Book κ} {o : F.Tables} {l : Grade.Gain F o}
    {η : Wide} {C A Δ : ℝ} {p : Grade.Raw l b η C A Δ}

namespace Fixed

variable (d : Fixed p v M J s q U B ζ hζ)
local notation "P₀" => d.table.pair
local notation "σ" => fun f : Graph => f.state v.axis b p.L p.D F

theorem point (hg : Admitted v M U true J g) (hu : Admitted v M U false J u) :
    (P₀) (vertex M s g) (vertex M s u) = Belt.joined p v J (Belt.axis M J) g u :=
  (d.table.point g u).trans (joined_point p hg hu)

set_option maxHeartbeats 1200000 in
theorem represent (hf : Fit F) (hu : 0 < U) :
    ∃ O : Space ℝ →ₗ[ℝ] Space ℝ →ₗ[ℝ] ℝ,
      (∀ x y, Same p.L x y → ∀ a, O x a = O y a) ∧
      (∀ x y, Same p.L x y → ∀ a, O a x = O a y) ∧
      ∀ {g u}, Admitted v M U true J g → Admitted v M U false J u →
        (P₀) (vertex M s g) (vertex M s u) = O ((σ) g) ((σ) u) := by
  have hz := Belt.chosen M.guard F.ratio.val J
  have hd : 2 ≤ M.guard := by linarith only [hf.one,(Graph.span hf M.spacing).1]
  have hc := Belt.common_clear d.full.safety hd F.ratio_ge d.full.small
  obtain ⟨O,h₁,h₂,he,_⟩ := Belt.table p v.pose hz hf d.full.toPacked hc
  refine ⟨O,h₁,h₂,?_⟩
  intro g u hg ht
  rw [d.point hg ht]
  exact (he _ _ (hz.admitted v p hf hg.1.full.safety M.spacing hg.1.full.internal
    hg.1.clear hu hg.1.remote true)
    (hz.admitted v p hf ht.1.full.safety M.spacing ht.1.full.internal
      ht.1.clear hu ht.1.remote false)).symm

end Fixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe
end
