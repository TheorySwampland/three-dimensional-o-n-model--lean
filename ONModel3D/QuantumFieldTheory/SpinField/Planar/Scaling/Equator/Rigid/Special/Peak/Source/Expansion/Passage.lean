module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Arrival
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Coarse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Converge
import Mathlib.Tactic.Linarith

/-! Pass from the true fields to the affine continuum slope.
No convergence rate for the two optical lengths is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed Cloud
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame Rate edge pricing)
open Critical
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B C t : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {a r x l v w : ℕ → ℝ} {φ : ℝ → ℝ} {z : ℕ → Site}
    {f g ω : ℕ → Point 2 → ℝ} {y : Point 2} {p q L : Point 2 → ℝ}

def curve {s : ℕ → ℝ} {X : ℕ → Observable} (A : Mixed.Table u ν s X) (φ : ℝ → ℝ)
    (p q L : Point 2 → ℝ) (y : Point 2) (t : ℝ) :=
  compactPair A φ (affine p q (t/2)) L 0 y

theorem passage (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hs : Sites u F l v w z ω y L) (hf : Along u F z B f g p q) :
    let Y := fun i => response (F i) (a i) (v i) (w i) (z i) (f i) (g i) (ω i)
    (∃ K : ℝ, (∀ᶠ i in u, Taylor K (Y i)) ∧ Taylor K (curve A φ p q L y)) ∧
      Tendsto (fun i => deriv (Y i) 0) u (𝓝 (deriv (curve A φ p q L y) 0)) := by
  intro Y
  obtain ⟨S,b,_,hb⟩ := arrival h A hs hf
  obtain ⟨δ,hδ,K,hK⟩ := coarse S b
  have ht : ∀ᶠ i in u, Taylor K (Y i) := by
    filter_upwards [hb,h.hole.eventually_le_const hδ] with i hi hj
    exact hK (h.setup.state i) hi hj
  obtain ⟨he,hd⟩ := Taylor.limit (g := curve A φ p q L y) ht
    (fun _ hm => hf.pointwise h A hs (half_mem hm))
  exact ⟨⟨K,ht,he⟩,hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
