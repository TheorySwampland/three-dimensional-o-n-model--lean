module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Reservoir.Plan
import Mathlib.Tactic.Ring

/-! The distance from an arbitrary reading at the first scale
to the actual edge is bounded by the tail price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Reservoir

open Set Filter Metric
open Refined.Cell (envelope)
open Refined.Dyadic (step)
open Cap.Window (Atoms Measurement read edge Plan Series ring)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H} {G : Ground H} {U : Motion H}
    {K : Submodule ℂ H} {B : VonNeumannAlgebra H} {E T : Set ℂ}
    {q κ t s r b δ i o : ℝ} {c : ℂ} {N : ℕ} {d : ℕ → ℝ}

def Sample (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ t : ℝ) (E T : Set ℂ)
    (n : ℕ) (y : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (D : ι → Set ℂ) (f : Finset (Finset ι) → ℝ),
      Measurement M x Ω κ (step t n) E T D f ∧ y = Window.read κ (step t n) E D f

def tail (C t : ℝ) (N : ℕ) (d : ℕ → ℝ) : ℝ :=
  ∑' j, C * Boundary.multiplier 40 40 *
    (d (j+N) / min (step t (j+N)) (step t (j+N+1)))

local notation "P" => placed (planeNet G.net) s

variable [TopologicalSpace.SeparableSpace H] {y : H} {C : ℝ}

theorem Schedule.diff (h : Schedule P x G.vacuum κ t E T N d r)
    (m : State G y s) (hl : Refinement.Length E C) {n : ℕ} (hn : N ≤ n)
    {a b : ℝ} (ha : Sample P x G.vacuum κ t E T n a)
    (hb : Sample P x G.vacuum κ t E T (n+1) b) :
    dist a b ≤ r * (C * Boundary.multiplier 40 40 *
      (d n / min (step t n) (step t (n+1)))) := by
  obtain ⟨_,_,_,_,_,u,rfl⟩ := ha
  obtain ⟨_,_,_,_,_,v,rfl⟩ := hb
  have hh : Atoms P x T (min (step t n/8) (step t (n+1)/8)) := by
    rcases le_total (step t n/8) (step t (n+1)/8) with h₁|h₁
    · rw [min_eq_left h₁]
      exact h.atoms _ hn
    rw [min_eq_right h₁]
    exact h.atoms _ (Nat.le_succ_of_le hn)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.rate n hn
  rw [Real.dist_eq,← mul_div_assoc,← mul_div_assoc]
  apply (le_div_iff₀ (lt_min u.step v.step)).mpr
  exact (Window.price m u v hh h₁ h₂ hl h₃ h₄).trans_eq (by ring)

theorem Schedule.tail (h : Schedule P x G.vacuum κ t E T N d r)
    (m : State G y s) (he : Circles (frontier E)) (hl : Refinement.Length E C)
    (h₁ : ∀ n ≥ N, ∃ y, Sample P x G.vacuum κ t E T n y)
    {a : ℝ} (ha : Sample P x G.vacuum κ t E T N a) :
    |a - edge P x G.vacuum κ (step t) E T| ≤ r * Reservoir.tail C t N d := by
  classical
  let V := Sample P x G.vacuum κ t E T
  let v (n : ℕ) := if hn : N ≤ n then if n = N then a else (h₁ n hn).choose else 0
  have hv (n : ℕ) (hn : N ≤ n) : V n (v n) := by
    unfold v
    rw [dite_eq_left hn]
    split
    · subst n
      exact ha
    exact (h₁ n hn).choose_spec
  have hs : Series P x G.vacuum κ (step t) E T v := eventually_atTop.2 ⟨N,hv⟩
  let D (j : ℕ) := C * Boundary.multiplier 40 40 *
    (d (j+N) / min (step t (j+N)) (step t (j+N+1)))
  have hd : Summable D := ((summable_nat_add_iff N).mpr h.cost).mul_left _
  have hb (j : ℕ) : dist (v (j+N)) (v (j+1+N)) ≤ r * D j := by
    rw [Nat.add_right_comm j 1 N]
    exact h.diff m hl (Nat.le_add_left _ _) (hv _ (Nat.le_add_left _ _))
      (hv _ (Nat.le_succ_of_le (Nat.le_add_left _ _)))
  have hz := dist_le_tsum_of_dist_le_of_tendsto₀ _ hb (hd.mul_left r)
    ((Window.limit m he h.plan hs).comp (tendsto_add_atTop_nat N))
  simpa only [zero_add,show v N = a by simp [v],Real.dist_eq,tsum_mul_left,Reservoir.tail,D] using hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Reservoir
end
