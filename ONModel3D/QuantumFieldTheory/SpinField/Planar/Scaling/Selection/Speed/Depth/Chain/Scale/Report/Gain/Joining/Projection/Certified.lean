module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Bounds

/-! Select the center of the same prefix experiment that is
used by the trial. Its one-cell estimate controls the full list. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open History (Stage Disclosure origin)
open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine)
open Real (log)

variable {A B U : Type} {m s n N j k L L₀ : ℕ}
    [Fintype U] [Nonempty U] [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {κ δ c C d D M ρ E : ℝ}
    {K : Word A m → Law U} {b : U → B} {l : List (Stage (Word A m × U))}
    {hp : ∀ S x, 0 < entries p S x}

variable [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {q : Letters B} {hq : ∀ S y, 0 < entries q S y} {H : Word A m → Law B}

open Tile (experiment contain format)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Feedback (summed)

variable {B₀ : Bounds}

/-- All estimates concern the given corrected kernel. The terminal
observation only retains the last reported letter at each site. -/
structure Certified (a : Bounds) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S y, 0 < entries q S y) (H : Word A m → Law B)
    (K : Word A m → Law U) (b : U → B) (l : List (Stage (Word A m × U))) : Prop where
  fine : Homogeneous p
  coarse : Homogeneous q
  lower : Lower p a.κ
  privateFloor : ∀ w u, a.δ ≤ (K w).mass u
  disclosure : Disclosure (b ∘ Prod.snd) l
  reports : Tile.Reports hp hq H
  output : ∀ w (g : B → ℝ), (K w).mean (g ∘ b) = (H w).mean g
  guards : ∀ L R : ℕ, ∀ h : 1 ≤ R, a.depth ≤ L → L ≤ R →
    ∀ t (u : Draw.Task l.length R), u.2.val ∈ box (3*R+2*L) →
      Deep (experiment (contain m h) hp K).mass
        ((format (contain m h) l b K (Tile.phase a.j R l.length)).ports a.j t u)
        u.2.val 0 L (a.T*(1+(L:ℝ))^3*exp (-(a.r*L)))
  terminal : ∀ {w n N : ℕ} (hn : n ≤ N), 2*w+32 ≤ n →
    Balance.Shield (historyLaw hp K N) (b ∘ Prod.snd) w (box_subset hn) (a.C*exp (-(a.c*n)))

omit [Nonempty A] [Nonempty U] in
theorem Certified.screen (h : Certified B₀ hp hq H K b l) (L : ℕ) (hL : B₀.depth ≤ L) :
    Screen hp K b l B₀.j L (B₀.T*(1+(L:ℝ))^3*exp (-(B₀.r*L))) := by
  intro R hR hr t a
  exact h.guards L R hR hL hr t (a,origin (8*R)) (origin (3*R+2*L)).property

theorem Certified.tails (h : Certified B₀ hp hq H K b l) :
    Tails (historyLaw hp K) (charge hp K l B₀.j) (B₀.height A U m l.length)
      (B₀.r/2) (B₀.fee A U m l.length) B₀.depth :=
  raw h.fine h.disclosure B₀.letter h.lower B₀.kernel h.privateFloor h.screen
    (B₀.fee_bound A U m l.length)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
