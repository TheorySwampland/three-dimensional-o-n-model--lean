module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Crop.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Row

/-! # The same physical short table at every refreshed height -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus.Frame

open Critical QFTInfra.Foundation Mesh
open Mesh.Root (Nets Trim)

variable {s : Frame} {a B m D : ℝ} {P : ℕ}

theorem Valid.rigid (hs : s.Valid) (hc : s.c = s.h^4)
    (hav : Mesh.Chain.Marked.Available s.ν s.W s.z s.N.k s.A a B s.d s.u s.n s.h D P)
    (ha : 0 < a) (hB : 1 ≤ B) (ht : ∀ η, Probe.Bounds s.ν s.h a B (s.view η))
    (hm : |m| ≤ Posterior.momentCost a B 2) :
    s.Rigid m (Probe.motionWeight a B * (Price.count s.N.k s.d * s.h⁻¹^3)^2 *
      Real.exp (-(s.M^2/4))) := by
  intro j hj
  have he (η : Height.Label) : s.view η =
      Root.markedTable s.N s.b (Nets.replaceHeight s.b s.w η) s.W s.ν s.z s.n s.h s.L
        (s.h^4) s.x s.y := by
    unfold view refresh
    rw [hc]
  unfold table at hj
  rw [hc] at hj
  obtain ⟨e,i,_,_,_,_,_,href⟩ := U_crop_weighted s.ν s.z s.W s.x s.y hs.ready
    hs.phase hs.length hs.positive j hj hav hs.left hs.right ha hB
    (fun η => by have hh := ht η; rw [he] at hh; exact hh)
  let V := fun η => U e i (s.view η)
  refine ⟨Index s.N (2*s.M), inferInstance, V, e, ?_, ?_⟩
  · intro η
    unfold V
    rw [he]
    exact (href η).1
  intro η
  unfold V
  rw [he]
  exact (href η).2 m hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus.Frame
end
