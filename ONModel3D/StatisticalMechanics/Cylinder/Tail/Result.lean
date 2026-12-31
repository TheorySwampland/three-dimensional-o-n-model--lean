module

public import ONModel3D.StatisticalMechanics.Cylinder.Tail.Prism
public import ONModel3D.StatisticalMechanics.Cylinder.Tail.Uniform
import ONModel3D.StatisticalMechanics.Cylinder.Spread.Moment
import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Result

/-! Posterior sign tails for the actual ordered spin ensemble.
The per-site field cutoff is uniform over the power, and the logarithmic
total-field threshold is chosen after the power. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail

open Filter
open Shape (widths)
open Excess (lower upper)

variable {N : ℕ+} {β ρ m δ : ℝ}

theorem band (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (P : ℕ) : ∃ h₀ > (0:ℝ), h₀ ≤ 1 ∧ Band N β P h₀ := by
  obtain ⟨W,hW,h⟩ := Spread.bounds N hβ P
  obtain ⟨r,hr,c,B,e,hc,hB,he,hp⟩ := Posterior.estimate hN hβ hm P hW h
  exact of_estimate hN hβ hm hr hc hB he hp

theorem envelope (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (P q : ℕ) : Envelope N β P q := by
  obtain ⟨_,hh,_,hb⟩ := band hN hβ hm P
  exact hb.envelope hh q

theorem uniform (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (B : ℕ+) : ∃ h₀ > (0:ℝ), h₀ ≤ 1 ∧ Displacement.Uniform N β B h₀ := by
  obtain ⟨h₀,hh,hu,hb⟩ := band hN hβ hm B.val
  exact ⟨h₀,hh,hu,hb.uniform⟩

theorem posterior (hN : 2 ≤ N.val) (hβ : 0 < β) (hord : 0 < spontaneousMagnetization N β)
    (hρ : 0 < ρ) (hm : 0 < m) (hδ : 0 < δ) (hd : δ < 1/32) :
    ∀ c : ℝ, 0 < c →
      Displacement.Posterior N β (fun L => Shape.field L ρ m (c * upper δ L)) := by
  obtain ⟨_,hh,_,hu⟩ := uniform hN hβ hord 2
  exact of_uniform hu hh hρ hm hδ hd

theorem radial_wide (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (r : ℕ) [NeZero r] : Radial.TailOn N β r Resistance.wide :=
  (envelope hN hβ hm r 32).radial_wide

theorem radial (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (r : ℕ) [NeZero r] : Radial.Tail N β r :=
  (radial_wide hN hβ hm r).narrow

theorem shape_decay (hN : 2 ≤ N.val) (hβ : 0 < β) (hord : 0 < spontaneousMagnetization N β)
    (hρ : 0 < ρ) (hm : 0 < m) (r : ℕ) [NeZero r] (q : ℕ) (hd : δ < 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      Decay N (length r L) L L β (Shape.field L ρ m t) q K :=
  (envelope hN hβ hord r q).shape_decay hρ hm hd

theorem shape (hN : 2 ≤ N.val) (hβ : 0 < β) (hord : 0 < spontaneousMagnetization N β)
    (hρ : 0 < ρ) (hm : 0 < m) (r : ℕ) [NeZero r] (hd : δ < 1) :
    ∃ K > (0:ℝ), ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      Conditional.Tail (Shape.ensemble N L β ρ m r t)
        (Sign.action β (Sign.period r L) (Shape.field L ρ m t)) K :=
  (envelope hN hβ hord r 32).shape hρ hm hd

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail
