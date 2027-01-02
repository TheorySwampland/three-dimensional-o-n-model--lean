module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Power
import Mathlib.Tactic.NormNum

/-! Match every refinement to an integral station chart and obtain the registration mesh at all sufficiently fine levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical
open Letter.Period.Magnetic.Packing (Grid gap_lower)
open Letter.Period.Magnetic.Report (center center_gap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Match
open Recovery.Letter.Bump (mesh)
open Projection.Registration
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : ℝ} {M : Projection.Registration.Model F}
    {V : Finset Site} {N n : ℕ}

open Filter
open Precision.Visit (fine_mesh)
open scoped Topology

theorem mesh_top (M : Projection.Registration.Model F) :
    ∀ᶠ N in atTop, (∃ p : ℤ, (Recovery.Letter.Bump.mesh N).val = F.period^p) →
      Patch.Mesh M 96 (resolution N) := by
  have ht : Tendsto (fun N => 1/(resolution N:ℝ)) atTop (𝓝 0) := by
    have hb : Tendsto resolution atTop atTop :=
      tendsto_atTop_mono (f := fun L : ℕ => L)
        (fun L => by unfold resolution width; omega) tendsto_id
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hb)
  have h₁ : Tendsto (fun N => M.radius*(1/(resolution N:ℝ))) atTop (𝓝 0) :=
    by simpa only [mul_zero] using ht.const_mul M.radius
  have h₂ : Tendsto (fun N => M.guard*(M.radius*(32*(1/(resolution N:ℝ))))) atTop (𝓝 0) :=
    by simpa only [mul_zero] using ((ht.const_mul 32).const_mul M.radius).const_mul M.guard
  filter_upwards [h₁.eventually (ge_mem_nhds zero_lt_one),
    h₂.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
    fine_mesh.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with N h₁ h₂ h₃ he
  exact ⟨resolution_pos N,grid he,h₁,h₂,(resolution_step N).trans_le h₃⟩

def refineAt (N b k : ℕ) := (width N*b^k - 1)/2

theorem width_refine (N : ℕ) {b : ℕ} (hb : _root_.Odd b) (k : ℕ) :
    width (refineAt N b k) = width N*b^k := by
  have hw : _root_.Odd (width N) := ⟨N,rfl⟩
  obtain ⟨j,hj⟩ := hw.mul (hb.pow : _root_.Odd (b^k))
  unfold refineAt
  rw [hj]
  unfold width
  omega

theorem exact_grid {χ : Atlas.Resolution} (hN : χ.N = resolution N) (hb : _root_.Odd χ.b)
    (k : ℕ) : χ.width k = resolution (refineAt N χ.b k) := by
  rw [Atlas.Resolution.width,hN,resolution,resolution,width_refine N hb,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
