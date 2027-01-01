module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Terminal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reduce the physical reverse walk to a zero initial forecast, a local exterior loss and a terminal centered estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine le_combine child child_mem index_iff extract)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (table kernel)
open Marginal
open Exterior (read)

variable {A : Type} [Fintype A] {m N n k r : ℕ}
    {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)

open Update (Layers)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ → Letters A} (hq : ∀ i S x, 0 < entries (q i) S x)
    {H : ℕ → ℕ → Layers A} {E B D P L U T Z I : ℝ}
    {G A₀ : ℕ → Word A N → Direction} {t : ℕ}

local notation "π₀" => extract (le_combine N m)
local notation "π₁" => (extract (le_combine N m) ∘ Prod.fst (β := Word A N))
local notation "P₀" => fun i => Sheet.law hc (hq i) N
local notation "μ" => fun i => table (q i) (hq i) (box N)
local notation "W₀" => fun i => Marginal.weight (H i) (combine N m)
local notation "W₁" => fun i => Marginal.weight (H i) N
local notation "e₀" => (Exterior.read (box n) : Word A (combine N m) → _)
local notation "e₁" => (Exterior.read (box n) : Word A N → _)
local notation "s₀" => order k r 0

set_option maxHeartbeats 1050000 in
theorem walk (hr : 0 < r) (hE : 0 ≤ E) (hB : 0 < B) (hD : 0 < D)
    (hP : 0 < P) (hT : 0 < T)
    (hz : ∀ x, A₀ 0 x = 0)
    (ht : ∀ i < t, K.push (q i) = q (i+1))
    (hu : ∀ i < t, Sheet.Ready hc (hq i) (hq (i+1)) (H i) (H (i+1)) e₁ k s₀ E B)
    (hg : ∀ i < t, BoundedJet (μ i) k (2*(2*(2*(2*s₀)))) D (G i))
    (hnext : ∀ i < t, G (i+1) = nextTest hc (hq i) (H i) (G i))
    (hA : ∀ i ≤ t, 0 < i → A₀ i = conditional (μ i).mass e₁ (W₁ i) (G i))
    (hO : ∀ i < t, BoundedJet (P₀ i) k (2*(2*s₀)) P (fun x =>
      conditional (P₀ i).mass (e₀ ∘ Prod.fst) (W₀ i ∘ Prod.fst) (G i ∘ π₁) x - A₀ i (π₀ x.1)))
    (htime : 0 < t)
    (hw : BoundedJet (μ t) k (2*(2*r)) U (W₁ t))
    (hi : BoundedJet (μ t) k (2*r) I
      (fun x => (project univ (μ t).mass e₁ (W₁ t) x)⁻¹))
    {v : Direction} (hv : BoundedJet (μ t) k (2*(2*r)) T (fun x => G t x - v))
    {z : ℕ → ℝ} (hpay : ∀ C, BoundedJet (μ t) k r C (G t) → |z t| ≤ Z * C)
    (hl : ∀ i < t, |z (i+1) - z i| ≤ L) :
    |z 0| ≤ bill k t (2*crossPrice E B D P) (4*B+1) I T U L Z := by
  refine end_read (p := P₀) (q := μ) (a := fun _ => π₁) (b := fun _ => Prod.snd)
    (c := fun _ => e₁ ∘ Prod.snd) (e := fun _ => e₁) (W := W₁)
    (V := fun i => W₀ i ∘ Prod.fst) (A := A₀) (G := G)
    hr (by unfold crossPrice payment; positivity) hT hz
    (fun i _ => input_box (hq i) (Meet.Terminal.support hc N)
      (Critical.Cut.box_subset (le_combine N m)))
    (fun i hi => output_box (hq i) (hq (i+1)) (Meet.Terminal.support hc N) (ht i hi))
    (fun i hi => controls hc (hq i) (hq (i+1)) hr hB (hu i hi)) ?_
    (hA t le_rfl htime) (Marginal.weight_one _ _) hw hi hv hpay hl
  intro i hi' d hd
  rw [hA (i+1) hi' (Nat.succ_pos i),hnext i hi']
  exact exterior_step hc (hq i) (hq (i+1)) (ht i hi') hr hB hD hP hE
    (hu i hi') (hg i hi') (hO i hi') hd

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
