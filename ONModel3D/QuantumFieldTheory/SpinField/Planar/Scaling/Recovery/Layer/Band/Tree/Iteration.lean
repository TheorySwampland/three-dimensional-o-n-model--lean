module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Merge

/-! Positive depths of a fixed block update. The history after
t+1 moves is exactly the initial word in a cube of side b^(t+1).
Conditional on the spins the terminal sensor is obtained by iterating
the ordinary one-step transformation of sitewise probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {c : Site} {L r : ℕ}

def extent (r : ℕ) : ℕ → ℕ
  | 0 => r
  | t+1 => combine r (extent r t)

theorem width_extent (r t : ℕ) : width (extent r t) = width r ^ (t+1) := by
  induction t with
  | zero => simp [extent]
  | succ t ih => rw [extent,width_combine,ih,pow_succ _ (t+1)]

theorem radius_extent (k r t : ℕ) :
    radius k (extent r t) = k ⌈/⌉ (width r ^ (t+1)) + 1 := by
  rw [radius,width_extent]

variable (K : Site → Word A r → Law A)

def power : (t : ℕ) → Site → Word A (extent r t) → Law A
  | 0 => K
  | t+1 => merge (power t) K

def push (p : Site → Law A) (i : Site) : Law A :=
  (Law.array fun d => p (child r i d)).bind (K i)

def iterate (Q : Sensor A c L) (t : ℕ) :=
  one Q (extent r t) (power K t)

theorem iterate_read (Q : Sensor A c L) (σ : Ω) (t : ℕ) :
    (iterate K Q t).output.read σ = (push K)^[t+1] (Q.read σ) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',← ih]
    funext i
    exact merge_read (power K t) K Q σ i

theorem power_lower {δ : ℝ} (h : ∀ i w a, δ ≤ (K i w).mass a)
    (t : ℕ) (i : Site) (w : Word A (extent r t)) (a : A) :
    δ ≤ (power K t i w).mass a := by
  cases t with
  | zero => exact h i w a
  | succ t =>
    let X := group A r (extent r t) w
    exact Law.bind_lower (Law.array fun d => power K t (child r i d) (X d)) (K i) (h i) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
