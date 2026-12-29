module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Basic
import Mathlib.Tactic.Positivity

/-! The linearized fine log likelihood approximates the actual log likelihood on the next box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open Finset Reference
open Meet.Reading (record positive)
open Meet.Taylor (table kernel direction logChange logCost loss moment)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : ℕ} {K : Channel (width r) A} {p q : Letters A} {κ : ℝ}

def coarseError (hc : Meet.Mixing.Interior K) (p : Letters A) (hq : ∀ W x, 0 < entries q W x)
    (s : ℕ) (y : Word A s) : ℝ :=
  direction (K.push p) (K.push q) (box s) y -
    ((table q hq (box (Tree.combine s r))).posterior (kernel (Meet.Terminal.support hc s)) y).mean
      (direction p q (box (Tree.combine s r)))

private theorem forward_one (hκ : 0 < κ) (hp : Lower p κ) (hq : Lower q κ) (s : ℕ)
    (hc : Meet.Mixing.Interior K) {u : ℕ} (hu : 0 < u) :
    Meet.Mixing.mean (K.push q) (box s) (fun y => |coarseError hc p (positive hq hκ) s y| ^ u) ≤
      logCost 0 ^ u * moment (table q (positive hq hκ) (box (Tree.combine s r)))
        (direction p q (box (Tree.combine s r))) (2 * u) := by
  let V := box (Tree.combine s r)
  let C := kernel (Meet.Terminal.support hc s)
  let P := table p (positive hp hκ) V
  let Q := table q (positive hq hκ) V
  have hread (y : Word A s) :
      WordJet.read 1 (Meet.Taylor.logarithm (Q.posterior C y) (logChange P Q)) =
        (Q.posterior C y).mean (direction p q V) := by
    rw [WordJet.read, sum_range_succ, sum_range_one, Meet.Taylor.log_zero, zero_add, Meet.Taylor.log_one]
    rfl
  have hpush (y : Word A s) : logChange (P.bind C) (Q.bind C) y =
      direction (K.push p) (K.push q) (box s) y := by
    change Real.log ((P.bind C).mass y / (Q.bind C).mass y) =
      Real.log (entries (K.push p) (box s) y / entries (K.push q) (box s) y)
    rw [Meet.Taylor.push (Meet.Terminal.support hc s) (positive hp hκ),
      Meet.Taylor.push (Meet.Terminal.support hc s) (positive hq hκ)]
  have h := Meet.Taylor.forward P Q C 0 hu
  simp only [Nat.zero_add, hread, hpush] at h
  rw [Meet.Taylor.push_mean (Meet.Terminal.support hc s) (positive hq hκ)] at h
  exact h

theorem coarse (hκ : 0 < κ) (hp : Lower p κ) (hq : Lower q κ) (s : ℕ)
    (hc : Meet.Mixing.Interior K) {u : ℕ} (hu : 0 < u) :
    let V := box (Tree.combine s r)
    Meet.Mixing.mean (K.push q) (box s) (fun y => |coarseError hc p (positive hq hκ) s y| ^ u) ≤
      logCost 0 ^ u * (2 * loss κ V ^ (2 * u) * (record p q V).moment (2 * u)) := by
  intro V
  exact (forward_one hκ hp hq s hc hu).trans
    (mul_le_mul_of_nonneg_left (Meet.Taylor.mixture hκ hp hq V (2 * u))
      (by unfold logCost; positivity))

theorem coarse_distance (hκ : 0 < κ) (hp : Lower p κ) (hq : Lower q κ) (s : ℕ)
    (hc : Meet.Mixing.Interior K) {u a : ℕ} {d : ℝ} (hu : 0 < u)
    (hd : distance (2 * u) a p q ≤ d) :
    let V := box (Tree.combine s r)
    Meet.Mixing.mean (K.push q) (box s) (fun y => |coarseError hc p (positive hq hκ) s y| ^ u) ≤
      logCost 0 ^ u * (2 * (loss κ V * ((1 + (Tree.combine s r : ℝ)) ^ a * d)) ^ (2 * u)) := by
  intro V
  exact (forward_one hκ hp hq s hc hu).trans
    (mul_le_mul_of_nonneg_left (Variation.box_moment hκ hp hq hu hd (Tree.combine s r))
      (by unfold logCost; positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
end
