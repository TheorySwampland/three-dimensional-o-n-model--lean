module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Tail.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Bridge.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the clipped comparison for two nested regions along a common unbounded sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Tail

open Set Metric Filter Real
open Refined.Surface (Sample State)
open Refined.Cell (envelope)
open Refined.Section (Bound)
open Refined.Boundary (factor multiplier)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Dyadic (step)
open scoped Topology Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {F E W : Set ℂ} {κ a b s C R γ t D B y z : ℝ} {u v f : ℕ → ℝ}
    {n j k : ℕ} {p : ℂ}

local notation "P" => placed (planeNet G.net) s

def upper (n : ℕ) (C γ : ℝ) := 4 * factor 40 * C + coefficient (amount n C) γ

theorem upper_pos (n : ℕ) (hC : 0 < C) (hg : 0 < γ) : 0 < upper n C γ :=
  add_pos (by have := Boundary.factor_pos 40; positivity) (coefficient_pos (amount_pos n hC) hg)

theorem away (hs : 0 < R) (hp : 18*a ≤ R) (hd : E \ F ⊆ closedBall p (R/20)) :
    Away (ball p R) F E a := by
  intro z hz w hw
  have h₁ := mem_closedBall.mp (hd (show w ∈ E \ F from
    ⟨hw.1,fun h => hw.2 (subset_closure h)⟩))
  have h₂ : R ≤ dist z p := le_of_not_gt fun h => hz (subset_closure (mem_ball.mpr h))
  linarith only [h₁,h₂,dist_triangle z w p,hp,hs]

variable [TopologicalSpace.SeparableSpace H]

theorem bound (m : State G x s) (ht : 0 < t) (hC : 0 < C) (hg : 0 < γ)
    (ha : 18*step t k ≤ R) (hb : R ≤ 19*step t k)
    (he : F ⊆ E) (hd : E \ F ⊆ closedBall p (R/20))
    {H₀ h₀ : ℝ} (hF : Rim n H₀ h₀ F) (hE : Rim n H₀ h₀ E)
    (hc : ∀ i ≥ k, decay P x G.vacuum κ C γ (ball p R) F E (step t i))
    (hj : ∀ i ≥ k, Joint P x G.vacuum κ (step t i) (ball p R) F E (u i) (v i))
    (hu : Tendsto u atTop (𝓝 y)) (hv : Tendsto v atTop (𝓝 z)) :
    |residual P x G.vacuum κ (ball p R) F E y z| ≤ upper n C γ * R^γ * R := by
  have hk := Dyadic.pos ht k
  have hr : 0 < R := by linarith only [hk,ha]
  have hw : E \ F ⊆ ball p R := hd.trans (closedBall_subset_ball (by linarith only [hr]))
  have hy : step t k ≤ R := by linarith only [hk,ha]
  have hm (i : ℕ) (hi : k ≤ i) : Away (ball p R) F E (step t i) := by
    apply away hr _ hd
    linarith only [ha,Bridge.decreasing ht hi]
  let f (i : ℕ) := residual P x G.vacuum κ (ball p R) F E (u i) (v i)
  refine total (f := f) ht hy hg (amount_pos n hC) ?_
    (((hv.sub hu).const_mul 2).sub_const _) (first hk hy hC hg he hw (hm k le_rfl) hb
      (hc k le_rfl) (hj k le_rfl))
  intro i hi
  have hi' := hi.trans (Nat.le_succ i)
  have hx := Dyadic.pos ht (i+1)
  have hz := (Bridge.decreasing ht hi').trans hy
  have heq : 2*step t (i+1) = step t i := by rw [Dyadic.half]; ring
  exact change m hx hC he hw (by rw [heq]; exact hm i hi) (hm _ hi')
    (hc _ hi') (hF.short p hx hz) (hE.short p hx hz) (by rw [heq]; exact hj i hi) (hj _ hi')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Tail
end
