module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Transport

/-! Any child contact inside the larger proximity radius is
witnessed by a neighboring pair of projected parent cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion

open Reference Finset Translation.Vacuum
open Real (exp)
open scoped Classical

variable {I X : Type} {G : Gas I} {S : Finset I}
    {U : I → Finset X} {N : X → Finset X}
    {d rank : I → ℕ} {a : I → ℂ} {B : ℝ}

variable {Y : Type} {p : X → Y} {W : I → ℝ} {C D : ℝ}

theorem reach (h : Local G S U N d B a) (hr : Set.InjOn rank ↑S)
    (hw : ∀ i, 0 ≤ W i) (hc : ∀ x, ∑ i ∈ S with x ∈ U i, W i * exp (2*(d i:ℝ)) ≤ C)
    (R : ℝ) (hR : 0 ≤ R)
    (hp : ∀ y, ∃ t : Finset X, (∀ x, p x = y → x ∈ t) ∧ t.card * (R*(C+4*B)) ≤ D)
    {H : Gas X} {M : Y → Finset Y}
    (hf : ∀ x y, H.clash x y → p y ∈ M (p x))
    (hn : ∀ x, (M x).card * D ≤ 1) (hd : 0 ≤ D) (hd' : D ≤ 1) :
    Budget (touch H (region U)) (atoms G S) (projected U p)
      (degree d) (fun i => R * weight G rank a W i) D := by
  have hs : ∀ i ∈ S, (U i).Nonempty := by
    intro i hi
    obtain ⟨x,hx,_⟩ := h.contact i hi i hi (G.self _)
    exact ⟨x,hx⟩
  refine budget h hr hw hc R hR hp ?_ hn hd hd'
  intro i hi j _ he
  suffices ¬ H.Apart (region U i) (region U j) by
    by_contra ht
    exact this fun x hx y hy hxy => ht ⟨p x,mem_image_of_mem p hx,
      p y,hf x y hxy,mem_image_of_mem p hy⟩
  rcases he with rfl|he
  · obtain ⟨x,hx⟩ := region_nonempty hs i hi
    exact fun ht => ht x hx x hx (H.self x)
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
