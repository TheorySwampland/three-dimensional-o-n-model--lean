module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Avoid

/-! Inclusion and pointwise agreement pass to the physical
face, in either orientation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Set Metric Real Biarc
open Latitude (widths)
open Bow.Fan (Chart)
open Terminal (view face)
open scoped Pointwise

variable {C θ β w l r : ℝ} {g : Chart} {X Y S U V : ℝ → Set ℂ} {p : ℝ → ℂ}

namespace Setup

theorem in_view (e : Setup C θ β w l g X Y) (hr : r ∈ widths)
    (hu : Fits w g X Y S U) :
    view θ r (S r) ∩ view θ r (g.disk r) ⊆ view θ r (U r) := by
  rintro _ ⟨⟨x,hx,rfl⟩,hy⟩
  exact ⟨x,(hu r hr).includes ⟨hx,(from_view e.base hr).mp hy⟩,rfl⟩

theorem out_view (hr : r ∈ widths) (hu : Fits w g X Y S U) :
    view θ r (U r) ⊆ view θ r (S r) ∪ view θ r (g.disk r) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ((hu r hr).inside hx).imp (fun hn => ⟨x,hn,rfl⟩) (fun hn => ⟨x,hn,rfl⟩)

theorem face_in (e : Setup C θ β w l g X Y) (hr : r ∈ widths)
    (hu : Fits w g X Y S U) (hv : Fits w g X Y S V) (a : Bool) :
    face a (view θ r (S r)) (view θ r (S r)) ∩
      face a (view θ r (g.disk r)) (view θ r (g.disk r)) ⊆
        face a (view θ r (U r)) (view θ r (V r)) := by
  cases a
  · exact fun _ h => fun hn => (out_view hr hv hn).elim h.1 h.2
  exact e.in_view hr hu

theorem face_out (e : Setup C θ β w l g X Y) (hr : r ∈ widths)
    (hu : Fits w g X Y S U) (hv : Fits w g X Y S V) (a : Bool) :
    face a (view θ r (U r)) (view θ r (V r)) ⊆
      face a (view θ r (S r)) (view θ r (S r)) ∪
      face a (view θ r (g.disk r)) (view θ r (g.disk r)) := by
  cases a
  · intro y hy
    by_cases h : y ∈ view θ r (S r)
    · exact Or.inr fun hn => hy (e.in_view hr hv ⟨h,hn⟩)
    exact Or.inl h
  exact out_view hr hu

theorem face_eq (e : Setup C θ β w l g X Y) (hr : r ∈ widths)
    (hu : Fits w g X Y S U) (hv : Fits w g X Y S V) (a : Bool)
    (hp : End g p) {z : Space} {y : ℂ}
    (hc : ‖stereo (tip θ p r) - z‖ ≤ (C/100)*w)
    (hn : ‖stereo y-z‖ < l) (hf : C*w < ‖stereo y-z‖) :
    y ∈ face a (view θ r (U r)) (view θ r (V r)) ↔
      y ∈ face a (view θ r (S r)) (view θ r (S r)) := by
  obtain ⟨x,rfl⟩ : ∃ x : ℂ, Level.orbit (θ,r) • x = y :=
    ⟨(Level.orbit (θ,r))⁻¹ • y,smul_inv_smul₀ (orbit_pos (z := (θ,r)) ⟨e.base,hr⟩).ne' y⟩
  have hm := e.outside hr hp hc hn hf
  cases a <;> simp only [face,Bool.false_eq_true,ite_false,ite_true,mem_compl_iff,
    from_view e.base hr,(hu r hr).fixed x hm,(hv r hr).fixed x hm]

end Setup

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
