module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Price.Comparison
import Mathlib.Tactic.Positivity

/-! Retain the individual bridge and vacuum readings before contracting their colors. Each uses the actual pair of endpoint templates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff

open Finset Network
open Network.Flow (Frame Sphere Fit Tuning Hulled Legal)
open Flow.Mark (Book Space Leg token)
open WordJet (Direction testNorm)
open QFTInfra.Foundation (Point radius)
open Reconcile.Dynamic (dual state)
open scoped Classical Matrix Topology

variable {κ : Type} {F : Frame κ} {q g : Sphere} {N : Tuning κ} {v : Flow.Family}
    {n k j m P : ℕ} {b : Book κ} {L : Space Direction →ₗ[Direction] Direction}

open Flow.Mark.Book (sphere)
open Current.Price (Comparison)
open Real (exp)
variable [Fintype κ] [DecidableEq κ]
    {W H E Z A D : ℝ} {T : ℕ} {X : Space Direction}
    {U : Space Direction →ₗ[Direction] Direction}

structure Assets (F : Frame κ) (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (k T : ℕ) (H : ℝ) : Prop where
  inverse : ∀ n < T, ∀ i j, testNorm k 1 (dual b L (sphere F.ratio Frame.unit n) i j) ≤ H
  bridge : ∀ n ≤ T, ∀ i j, testNorm k 1
    (L (state b L (dual b L) F (F.bridge i j n))) ≤ H
  vacuum : ∀ n < T, ∀ i, testNorm k 1
    (L (state b L (dual b L) F (F.vacantChain i n))) ≤ H

omit [Fintype κ] [DecidableEq κ] in
theorem observed {u v : Direction} (hH : 1 ≤ H) (hz : Z ≤ 1)
    (h₀ : testNorm k 1 v ≤ H) (h : testNorm k 1 (u-v) ≤ Z) : testNorm k 1 u ≤ 2*H := by
  conv_lhs => rw [← sub_add_cancel u v]
  exact (map_add_le_add ..).trans ((add_le_add (h.trans (hz.trans hH)) h₀).trans_eq
    (two_mul _).symm)

theorem assets (he : F.ends = b.ends) (hf : Fit F) (hp : Flow.Slot.Placement F (1/3))
    {f : Flow.Family → Direction} (hH : 1 ≤ H) (hz : Z ≤ 1)
    (hr : Cost.Recorded F b L g k T Z f)
    (hd : ∀ n < T, ∀ i j, testNorm k 1 (dual b L (sphere F.ratio g n) i j) ≤ 2*H)
    (ht : ∀ n ≤ T, ∀ i j, testNorm k 1 (f (F.bridge i j n)) ≤ H)
    (hv : ∀ n < T, ∀ i, testNorm k 1 (f (F.vacantChain i n)) ≤ H) :
    Assets F b (Gram.localize L g) k T (2*H) := by
  constructor
  · intro n hn i j
    rw [Gram.inverse,Gram.shell,Gram.origin]
    exact hd n hn i j
  · intro n hn i j
    refine observed hH hz (ht n hn i j) ?_
    obtain ⟨_,_,h₁,h₂⟩ := hr.marked n hn i j
    rwa [Restrict.ladder he h₁ hf hp] at h₂
  intro n hn i
  refine observed hH hz (hv n hn i) ?_
  obtain ⟨_,_,h₁,h₂⟩ := hr.empty n hn i
  rw [Flow.Frame.vacantChain,Restrict.empty he h₁ hf hp (g := Frame.unit)
    ⟨0,(zpow_zero _).symm⟩] at h₂
  exact h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff
end
