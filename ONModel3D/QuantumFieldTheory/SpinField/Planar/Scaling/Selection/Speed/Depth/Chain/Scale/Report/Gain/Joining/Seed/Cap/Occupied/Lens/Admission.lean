module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Rear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.State
import Mathlib.Tactic.Linarith

/-! The pullback of the equatorial pole is clear of the entire
original graph. This permits the exterior continuation on each
unexpanded state, before selecting any of its branches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Finset Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Spherical.Mixed (Graph)
open Spherical.Mixed.Magnetic (allowed Valid)

variable {κ : Type} [Fintype κ] {F : Frame κ} {c : Point 2} {r U d : ℝ}
    {g : Graph} {z w y t : Atlas.Space} {x : Space ℝ}

theorem allowed_affine (q : Sphere)
    (he : ∀ p ∈ Atlas.openDomain z w, q.1 + q.2.val • p ∈ Atlas.openDomain y t)
    (hx : x ∈ allowed ℝ z w) : affine ℝ q x ∈ allowed ℝ y t := by
  refine Submodule.span_induction (p := fun u _ => affine ℝ q u ∈ allowed ℝ y t)
    ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hu hv => by rw [map_add]; exact Submodule.add_mem _ hu hv)
    (fun _ _ _ hu => by rw [map_smul]; exact Submodule.smul_mem _ _ hu) hx
  rintro _ ⟨u,hu,rfl⟩
  let a : Network.Flow.Family := ⟨u.1,fun i => .inl (placeLeg q (u.2 i).pin)⟩
  have ha : Valid y t a := by
    intro i
    have hh : (u.2 i).pin.1 = (u.2 i).center := by cases u.2 i <;> rfl
    change q.1 + q.2.val • (u.2 i).pin.1 ∈ _
    rw [hh]
    exact he _ (hu i)
  rw [affine_product]
  exact ha.word

variable {o : F.Tables} {l : Grade.Gain F o} {b : Book κ} {η : Wide} {C A Δ : ℝ}

theorem View.admitted (v : View F c r) (p : Grade.Sample l b η C A Δ)
    (hf : Fit F) (hp : g.Protected d F.ratio.val)
    (hd : 16*(F.protect*F.period) ≤ d)
    (hi : g.Internal d F.ratio.val) (hc : g.Clearance d F.ratio.val v.axis)
    (hu : 0 < U) (hr : v.remote U g) (k : Bool) :
    affine ℝ v.pose (g.state v.axis b p.L p.D F) ∈ allowed ℝ (Lens.pole k) equator := by
  have hs : g.Clearance (d/2) F.ratio.val v.axis := by
    intro i
    linarith only [hc i,dist_nonneg (x := g.point i) (y := -v.axis)]
  have hh := Graph.carries_state b p.D hf hp hd hi v.norm_axis hs (v.second_norm k)
    (v.second_clear k hu hc hr) (Mixed.Magnetic.agree p.data.conformal v.norm_axis (v.second_norm k))
  exact allowed_affine v.pose (v.domain k) hh.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end
