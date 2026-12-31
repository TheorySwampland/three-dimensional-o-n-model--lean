module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Clearance.Arc
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Patch
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single isolated support gives a patch of prescribed
radius. Its frontier persists along a branch inside the annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clearance

open Set Metric Transverse
open scoped ComplexConjugate Topology Classical

variable {p q c x y z u v : ℂ} {r s t d ρ ε a K R : ℝ}

variable {i j : ℂ × ℝ} {L : Finset (ℂ × ℝ)} {n : ℕ}

variable {N : Set ℂ}

def Simple (N : Set ℂ) (p : ℂ) (r : ℝ) (z : ℂ) (ε : ℝ) : Prop :=
  N ∩ ball z ε = ball p r ∩ ball z ε ∨
  N ∩ ball z ε = (closedBall p r)ᶜ ∩ ball z ε

private theorem simple (hN : interior (closure N) = N) (hr : 0 < r) (hz : dist z p = r)
    (hf : z ∈ frontier N) (hε : 0 < ε) (hs : 4*ε < r)
    (hc : frontier N ∩ ball z ε ⊆ sphere p r) : Simple N p r z ε := by
  have ho : IsOpen N := hN ▸ isOpen_interior
  have he : IsOpen (N ∩ ball z ε) := ho.inter isOpen_ball
  have hi : IsPreconnected (ball z ε ∩ ball p r) :=
    ((convex_ball z ε).inter (convex_ball p r)).isPreconnected
  have hl := choose_side ho hi fun _ hx h =>
    (mem_ball.mp hx.2).ne (mem_sphere.mp (hc ⟨h,hx.1⟩))
  have hu := choose_side ho (outer_lens hz hr hε hs) fun _ hx h =>
    hx.2 (mem_closedBall.mpr (mem_sphere.mp (hc ⟨h,hx.1⟩)).le)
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
  have h := open_under ho hr
    (h₁.trans (compl_subset_compl.mpr subset_closure))
    (h₂.trans (compl_subset_compl.mpr subset_closure))
  obtain ⟨y,hy,hyz⟩ := Metric.mem_closure_iff.mp hf.1 ε hε
  exact (h (mem_ball.mpr ((dist_comm y z).trans_lt hyz)) hy).elim

theorem Simple.front (h : Simple N p r z ε) (hr : 0 < r) (hy : dist y p = r)
    (he : y ∈ ball z ε) : y ∈ frontier N := by
  have ht : IsOpen (ball z ε) := isOpen_ball
  have hu : y ∈ frontier N ∩ ball z ε := by
    rw [← frontier_inter_open_inter ht]
    rcases h with h|h
    · rw [h,frontier_inter_open_inter ht,frontier_ball p hr.ne']
      exact ⟨mem_sphere.mpr hy,he⟩
    rw [h,frontier_inter_open_inter ht,frontier_compl,frontier_closedBall p hr.ne']
    exact ⟨mem_sphere.mpr hy,he⟩
  exact hu.1

structure Window (L : Finset (ℂ × ℝ)) (N : Set ℂ) (c : ℂ) (s a R ρ : ℝ) (n : ℕ) : Prop where
  fine : Fine s a R
  family : Family L s R n
  clear : Clear L s a ρ c
  regular : interior (closure N) = N
  cover : frontier N ⊆ ⋃ i ∈ L, sphere i.1 i.2

variable (w : Window L N c s a R ρ n)
include w

theorem Window.isolate (hi : i ∈ L) (hx : dist x i.1 = i.2)
    (hw : |dist x c-ρ| < a*s) (hj : j ∈ L) (hy : dist y j.1 = j.2)
    (hd : dist x y ≤ s^12) : i = j := by
  by_contra hn
  have hu : Near i j s x := ⟨hx,by rw [← hy]; exact (abs_dist_sub_le ..).trans hd⟩
  have ht := w.clear.apart i hi j hj hn x hu
  rw [abs_sub_comm] at ht
  linarith only [hw,ht,abs_nonneg (dist x c-ρ)]

theorem Window.simple (hi : i ∈ L) (hx : dist x i.1 = i.2)
    (hw : |dist x c-ρ| < a*s) (hf : x ∈ frontier N) (he : 0 < ε) (hl : ε ≤ s^12) :
    Simple N i.1 i.2 x ε := by
  have hs := w.fine.pos
  have hr := w.family.lower i hi
  refine Clearance.simple w.regular ((pow_pos hs 4).trans_le hr) hx hf he ?_ ?_
  · linarith only [w.fine.lower,hr,he,hl]
  intro y hy
  obtain ⟨j,hj,hy'⟩ := mem_iUnion₂.mp (w.cover hy.1)
  have hd : dist x y ≤ s^12 := (dist_comm x y).trans_le ((mem_ball.mp hy.2).le.trans hl)
  rw [w.isolate hi hx hw hj (mem_sphere.mp hy') hd]
  exact hy'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clearance
