module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Extension
import Mathlib.Tactic.Linarith

/-! Separate the cost of a sweep from the tip price. A sweep
obtained by exhaustion of straight sides also suffices. -/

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

theorem price [TopologicalSpace.SeparableSpace H]
    (p : Track D W L R Y r l d) (hsz : s ∈ Ioc (0:ℝ) (1/1000))
    (q : Lower.Source G τ V) (v : Vacuum (ξ T))
    (hr : Corner.Rotations G ξ) (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (ho : IsOpen L) (ho' : IsOpen R) (hy : IsOpen Y) (hw : IsOpen W)
    (hb : Bornology.IsBounded R) (he : L ⊆ R) (hd : Disjoint R Y)
    (hs : Seam 𝓜 (frontier W)) (hs' : Seam 𝓜 (frontier (sector D r l)))
    (hk : sweepCost (ξ T) 𝓜 D W (cone s g) r l ≤ ENNReal.ofReal ((10^15 * log (exp 1/g))*C))
    (ha : |a| ≤ 11) (hg : 0 < g) (ht : 10000000*g ≤ s)
    (hR : R ∩ ball 0 (2*s) = Strong.Hinge.arc (axis 0) a ∩ ball 0 (2*s))
    (hY : Disjoint Y (ball 0 (2*s))) (hp : Paid (ξ T) 𝓜 (s/2) (4*g) (-a) b) :
    chargeAt (ξ T) (𝓜 L) (𝓜 R) (𝓜 Y) ≤ fare l g d b C := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have ht' (t : ℝ) (ht' : t ∈ Icc d (l-d)) : Pin a t s g :=
    ⟨ha,⟨p.positive.le.trans ht'.1,by linarith only [p.endTime.2,ht'.2,p.positive]⟩,hsz,hg,ht⟩
  exact (p.charge q v hr hc ho ho' hy hw hb he hd hs hs'
    (fun t hh => (ht' t hh).price m hr hR hY hp)).trans (add_le_add
      (mul_le_mul_of_nonneg_left hk bot_le) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn
end
