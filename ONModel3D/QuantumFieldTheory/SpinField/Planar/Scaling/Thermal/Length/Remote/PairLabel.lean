module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Jump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Exterior

/-! A pair of radii gives the same price on both sorts of graph.
The larger radius is a peak, whereas the scale condition on the
smaller radius only concerns its inner two-point values. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram
open Critical (slidingConstant)
open Critical.Drop (axial)
open NonGaussian.Bridge (freeGraph)
open Weak (level)
open Weak.Choose (width)
open Weak.Lower (portion)
open Ring.Patch (oneRoot)
open Current.Twist.Row.Jump (ceiling)

variable {β : Band} {c ξ K H : ℝ} {s t N l L B M i D : ℕ}

structure PairLabel (β : Band) (ξ H : ℝ) (N s t l L B : ℕ) : Prop where
  ordinary : ∀ S, Labels (freeGraph (in_band β.property).1.le (box N)) id S β ξ H s t l L B
  identified : ∀ R : Finset ↥(box N), R.Nontrivial → ∀ S,
    Labels (Ring.identify (freeGraph (in_band β.property).1.le (box N)) (oneRoot R))
      (oneRoot R) S β ξ H s t l L B

theorem Uniform.jump (h : Uniform (in_band β.property).1.le K N l t)
    (a : Scale L B M) (hcov : Cover D) (hD : 1 ≤ D) (hl : D+3 ≤ l)
    (hL : 6 ≤ L) (hl' : l < L) (ht : 1 ≤ t)
    (hs : M*t ≤ 2^i) (hw : width L * t ≤ 2^i) (hp : Weak.Peak β i)
    (hi : Inner β c t) (hc : 0 < c)
    (he : 12 * axial (XY.freeState β) (L*t) ≤ c/2 * level β t ^ 2)
    (hH : 0 < H) (hK : 0 ≤ K) (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ portion B/8)
    (hy : 2 * ((L:ℝ)+3)^2 * slidingConstant * X β t ≤ portion B/8 * X β (2^i))
    (hlabel : PairLabel β ξ H N (2^i) t l L B) :
    Uniform (in_band β.property).1.le
      (ceiling (portion B) (factor c) ξ H K L (2^i) t) N l (2^i) := by
  have hl₀ : 4 ≤ l := by omega
  constructor
  · intro S
    refine a.jump (β := β) hL hl₀ hl' ht hs hw hi hc he hH hK hξ hu hy id S
      ?_ (hlabel.ordinary S) (h.ordinary S)
    intro w p _ q _ hq
    exact clear (in_band β.property) hq (Nat.mul_le_mul_right _ (show 3 ≤ l by omega))
      (le_refl q)
  · intro R hR S
    refine a.jump (β := β) hL hl₀ hl' ht hs hw hi hc he hH hK hξ hu hy (oneRoot R) S
      ?_ (hlabel.identified R hR S) (h.identified R hR S)
    intro w p hf q hq hm
    exact hcov.full hD hl β.property hp hq hR hm hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
