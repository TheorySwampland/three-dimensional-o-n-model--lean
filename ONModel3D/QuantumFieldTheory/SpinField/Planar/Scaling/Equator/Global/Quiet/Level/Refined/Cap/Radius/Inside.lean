module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Radius.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Vary the radius of an inner disk in a fixed chart. Its relative
commutant is the open annulus except at countably many radii. The
inner centre may differ from the centre of the chart. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Radius

open Set Metric Filter
open Loop.Time
open Cell (Dilates InteriorExact ExteriorExact)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {p c : ℂ} {R t : ℝ}

local notation "M" => planeNet G.net

private theorem reverse (q : Lower.Source G τ V) {D : ℝ → Set ℂ} {J : Set ℝ}
    (hb : ∀ t ∈ J, Bornology.IsBounded (D t)) (ho : ∀ t ∈ J, IsOpen (D t))
    (hn : ∀ t ∈ J, (D t).Nonempty)
    (hl : ∀ s ∈ J, ∀ t ∈ J, s < t → closure (D t) ⊆ D s) :
    {t ∈ J | (M (closure (D t))ᶜ).commutant ≠ M (D t)}.Countable := by
  have he := Dual.countable_exception (D := fun r => D (-r)) (I := {r | -r ∈ J}) q
    (fun _ hr => hb _ hr) (fun _ hr => ho _ hr) (fun _ hr => hn _ hr)
    (fun _ hr _ hs h => hl _ hs _ hr (neg_lt_neg h))
  refine (he.image Neg.neg).mono ?_
  intro r hr
  exact ⟨-r,by simpa using hr,neg_neg _⟩

theorem inside (q : Lower.Source G τ V) (hd : Dilates G) (p c : ℂ) (R : ℝ) :
    {t ∈ Ioo 0 (R-dist c p) | ¬ InteriorExact M (ball p R) (ball c t)}.Countable := by
  let D t := move c t ⁻¹' (ball p R \ closure (ball c t))
  have hh : {t ∈ Ioo 0 (R-dist c p) | (M (closure (D t))ᶜ).commutant ≠ M (D t)}.Countable := by
    refine reverse q ?_ ?_ ?_ ?_
    · intro t ht
      unfold D
      rw [pull_diff c ht.1,move_fixed c p ht.1]
      exact isBounded_ball.subset sdiff_subset
    · intro t ht
      unfold D
      rw [move_eq c ht.1]
      exact (isOpen_ball.sdiff isClosed_closure).preimage (Homeomorph.continuous _)
    · intro t ht
      exact pull_nonempty c ht.1 (room ht.1 (by linarith only [ht.2]))
    · intro s hs t ht h
      unfold D
      rw [pull_diff c ht.1,pull_diff c hs.1]
      exact strict_difference (by rw [move_disk c ht.1]; exact isOpen_ball)
        (fixed_strict (by linarith only [hs.1,hs.2]) hs.1 h) (moving_strict c hs.1 h)
  refine hh.mono ?_
  rintro t ⟨ht,he⟩
  refine ⟨ht,fun hu => he ?_⟩
  have hw : Seamless M := ⟨q.planar,q.circles⟩
  have hs : 0 < 1+t := by linarith only [ht.1]
  have hR : 0 < R := by linarith only [ht.1,ht.2,(dist_nonneg : 0 ≤ dist c p)]
  apply (inner (zoom_acts q hd c hs) isOpen_ball isBounded_ball isOpen_ball isBounded_ball).mp
  change InteriorExact M (move c t ⁻¹' ball p R) (move c t ⁻¹' ball c t)
  unfold D at hu
  rw [pull_diff c ht.1,move_fixed c p ht.1,move_disk c ht.1] at hu
  rw [move_fixed c p ht.1,move_disk c ht.1]
  exact Cell.interior_exact hw (Cell.disk hw _ (div_pos hR hs)) isOpen_ball
    (Cell.disk hw _ (div_pos ht.1 hs)) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Radius
