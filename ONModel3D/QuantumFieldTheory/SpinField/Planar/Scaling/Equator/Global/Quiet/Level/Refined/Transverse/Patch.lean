module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Lens
import Mathlib.Tactic.Linarith

/-! Near a point on a single supporting circle the interior and
exterior lenses are each entirely on one side of the region. For a
regular open region bordering that point, exactly one lens is in the
region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse

open Set Metric
open scoped Topology ComplexConjugate

variable {N S T : Set ℂ} {p q c x y z u v : ℂ} {r s t d ρ ε C : ℝ}

private theorem choose_side (ho : IsOpen N) (hs : IsPreconnected S)
    (h : ∀ x ∈ S, x ∉ frontier N) : S ⊆ N ∨ S ⊆ (closure N)ᶜ := by
  refine hs.subset_or_subset ho isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) ?_
  intro x hx
  by_cases he : x ∈ closure N
  · exact .inl (interior_subset (by_contra fun hn => h x hx ⟨he,hn⟩))
  exact .inr he

private theorem open_inside (ho : IsOpen S) (hr : 0 < r)
    (h : ∀ x ∈ S, x ∉ (closedBall p r)ᶜ) : S ⊆ ball p r := by
  have he : S ⊆ closedBall p r := fun _ hx => not_not.mp (h _ hx)
  rw [← ho.interior_eq,← interior_closedBall p hr.ne']
  exact interior_mono he

private theorem open_outside (ho : IsOpen S) (hr : 0 < r)
    (h : ∀ x ∈ S, x ∉ ball p r) : S ⊆ (closedBall p r)ᶜ := by
  have he : S ⊆ (ball p r)ᶜ := fun _ hx => h _ hx
  rw [← ho.interior_eq,← closure_ball p hr.ne',← interior_compl]
  exact interior_mono he

private theorem open_under (ho : IsOpen T) (hr : 0 < r)
    (h₁ : ball z ε ∩ ball p r ⊆ Tᶜ) (h₂ : ball z ε ∩ (closedBall p r)ᶜ ⊆ Tᶜ) :
    ball z ε ⊆ Tᶜ := by
  have he := open_inside (ho.inter (show IsOpen (ball z ε) from isOpen_ball)) hr
    (p := p) (fun _ hx hi => h₂ ⟨hx.2,hi⟩ hx.1)
  exact fun _ hz ht => h₁ ⟨hz,he ⟨ht,hz⟩⟩ ht

theorem classify (hN : interior (closure N) = N) (hr : 0 < r) (hz : dist z p = r)
    (hf : z ∈ frontier N) (hε : 0 < ε) (hs : 4*ε < r)
    (hc : frontier N ∩ ball z ε ⊆ sphere p r) : Patch N z := by
  have ho : IsOpen N := hN ▸ isOpen_interior
  have he : IsOpen (N ∩ ball z ε) := ho.inter isOpen_ball
  have hi : IsPreconnected (ball z ε ∩ ball p r) :=
    ((convex_ball z ε).inter (convex_ball p r)).isPreconnected
  have hl := choose_side ho hi fun _ hx h =>
    (mem_ball.mp hx.2).ne (mem_sphere.mp (hc ⟨h,hx.1⟩))
  have hu := choose_side ho (outer_lens hz hr hε hs) fun _ hx h =>
    hx.2 (mem_closedBall.mpr (mem_sphere.mp (hc ⟨h,hx.1⟩)).le)
  refine ⟨p,r,hr,hz,ε,hε,?_⟩
  rcases hl with h₁|h₁ <;> rcases hu with h₂|h₂
  · have h : ball z ε ⊆ closure N := by
      have hm : N ⊆ (closure N)ᶜᶜ := by rw [compl_compl]; exact subset_closure
      simpa only [compl_compl] using open_under isClosed_closure.isOpen_compl hr
        (h₁.trans hm) (h₂.trans hm)
    have hn : ball z ε ⊆ N := by
      rw [← hN,← (show IsOpen (ball z ε) from isOpen_ball).interior_eq]
      exact interior_mono h
    exact (hf.2 (by rw [ho.interior_eq]; exact hn (mem_ball_self hε))).elim
  · left
    have h := open_inside he hr (p := p) fun _ hx hi => h₂ ⟨hx.2,hi⟩ (subset_closure hx.1)
    exact Subset.antisymm (fun _ hx => ⟨h hx,hx.2⟩) (fun _ hx => ⟨h₁ ⟨hx.2,hx.1⟩,hx.2⟩)
  · right
    have h := open_outside he hr (p := p) fun _ hx hi => h₁ ⟨hx.2,hi⟩ (subset_closure hx.1)
    exact Subset.antisymm (fun _ hx => ⟨h hx,hx.2⟩) (fun _ hx => ⟨h₂ ⟨hx.2,hx.1⟩,hx.2⟩)
  · have h := open_under ho hr
      (h₁.trans (compl_subset_compl.mpr subset_closure))
      (h₂.trans (compl_subset_compl.mpr subset_closure))
    obtain ⟨x,hx,hxz⟩ := Metric.mem_closure_iff.mp hf.1 ε hε
    exact (h (mem_ball.mpr ((dist_comm x z).trans_lt hxz)) hx).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse
