module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Track
import Mathlib.Tactic.Linarith

/-! A track with straight or curved readings, charged from its
route and its tip estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn

open Real Metric Set Loop.Time Pivot
open Strong.Hinge (Paid)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {D W L R Y : Set ℂ} {r l s g t a d b C : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}

local notation "𝓜" => planeNet G.net

theorem track [TopologicalSpace.SeparableSpace H]
    (p : Track D W L R Y r l d) (h : Pivot.Strip D W r l s g)
    (hroute : Orbit.Route D r l g)
    (q : Lower.Source G τ V) (v : Vacuum (ξ T))
    (hr : Corner.Rotations G ξ) (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (ho : IsOpen L) (ho' : IsOpen R) (hy : IsOpen Y) (hw : IsOpen W)
    (hb : Bornology.IsBounded R) (he : L ⊆ R) (hd : Disjoint R Y)
    (hs : Seam 𝓜 (frontier W)) (hs' : Seam 𝓜 (frontier (sector D r l)))
    (hD : Seam 𝓜 (frontier D)) (hC : 0 ≤ C) (hu : Pivot.Uniform (ξ T) 𝓜 C)
    (ha : |a| ≤ 11) (hg : 0 < g) (ht : 10000000*g ≤ s)
    (hR : R ∩ ball 0 (2*s) = Strong.Hinge.arc (axis 0) a ∩ ball 0 (2*s))
    (hY : Disjoint Y (ball 0 (2*s))) (hp : Paid (ξ T) 𝓜 (s/2) (4*g) (-a) b) :
    chargeAt (ξ T) (𝓜 L) (𝓜 R) (𝓜 Y) ≤ fare l g d b C := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  exact price p ⟨by linarith only [hg,h.inside],h.small.trans h.size.2⟩ q v hr hc ho ho' hy hw
    hb he hd hs hs' (Orbit.Strip.cost h hroute m hr v hD hs hs' hu hC) ha hg ht hR hY hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn
end
