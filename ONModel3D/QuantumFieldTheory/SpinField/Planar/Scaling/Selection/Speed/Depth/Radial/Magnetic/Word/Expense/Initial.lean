module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Fixed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! For a fixed word and depth, bound the costs uniformly over all directions and all positive reference pairs above a prescribed floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1000000

open Critical Filter Finset Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox thickness shell Index axis)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k n : ℕ} {K : Channel (width m) A} {w : List Signal.Mark}
    {U : ℤ → Expansion ℕ A X} {l : Filter ℕ} {S : Finset Site}
    {mark : Fin 2 → A → ℝ} {δ M : ℝ}
local notation "Y" => shell m g (thickness 4 j)
local notation "V" => Survey.sites K Y w

namespace Fixed

variable [Nonempty A]
    (h : ∀ i S w, Meet.BoundedCoeff l (U i S w))
    (ha : ∀ s i, Baseline U s i)
variable (g j)
local notation "G" => Profile.test U s (-(j:ℤ))
include h ha

theorem mass_at (K : Channel (width m) A) (w : List Signal.Mark) (k n : ℕ)
    (o : Survey.Record Y w A) :
    ∃ M ≥ (1:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
      Survey.massCost K Y w U s (-(j:ℤ)) x k o ^ n ≤ M := by
  obtain ⟨c,hc,hc'⟩ := floor (X := X) _ (Survey.joint_pos K Y w o)
  obtain ⟨M,hM,he⟩ := unit h (-(j:ℤ)) (Survey.joint K Y w o) k hc
  refine ⟨(1+M)^n,one_le_pow₀ (le_add_of_nonneg_right hM),?_⟩
  filter_upwards [he] with s hs x hx
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (apply_nonneg ..))
    (add_le_add le_rfl (hs x hx (hc' (ha s _)))) _

theorem leg_at (K : Channel (width m) A) (mark : Fin 2 → A → ℝ)
    (w : List Signal.Mark) (k n : ℕ) (hδ : 0 < δ)
    (i : Index w) (o : Survey.Output Y w A i) :
    ∃ M ≥ (1:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
      δ ≤ Real.sqrt (Profile.base (Profile.test U s (-(j:ℤ)) (Survey.reference K Y mark w i))) →
      Survey.legCost K Y mark w U s (-(j:ℤ)) x k i o ^ n ≤ M := by
  let f := Survey.singleDraw K Y w i o
  let t := Survey.reference K Y mark w i
  let u := fun y => f y * Survey.marker K Y mark w i y
  obtain ⟨c,hc,hc'⟩ := floor (X := X) f fun y => (Survey.draw K Y w i y).positive o
  obtain ⟨L,hL,hl⟩ := unit h (-(j:ℤ)) f k hc
  obtain ⟨R,hR,hr⟩ := unit h (-(j:ℤ)) t k (pow_pos hδ 2)
  obtain ⟨T,hT,ht⟩ := test h (-(j:ℤ)) u k
  let M := 1+L+R+(c*δ)⁻¹*T
  have hM : 1 ≤ M :=
    ((le_add_of_nonneg_right hL).trans (le_add_of_nonneg_right hR)).trans
      (le_add_of_nonneg_right (by positivity))
  refine ⟨M^n,one_le_pow₀ hM,?_⟩
  filter_upwards [hl,hr,ht] with s hl hr ht x hx hb
  have hp : 0 < Real.sqrt (Profile.base (Profile.test U s (-(j:ℤ)) t)) := hδ.trans_le hb
  have hh : δ^2 ≤ Profile.base (Profile.test U s (-(j:ℤ)) t) := (pow_le_pow_left₀ hδ.le hb 2).trans_eq
    (Real.sq_sqrt (Real.sqrt_pos.mp hp).le)
  have he := hc' (ha s (-(j:ℤ)))
  have hu : c*δ ≤ Profile.base (Profile.test U s (-(j:ℤ)) f)*Real.sqrt (Profile.base (Profile.test U s (-(j:ℤ)) t)) :=
    mul_le_mul he hb hδ.le (hc.le.trans he)
  have hv := (mul_pos hc hδ).trans_le hu
  unfold Survey.legCost
  dsimp only
  refine pow_le_pow_left₀ (add_nonneg (add_nonneg
    (add_nonneg zero_le_one (apply_nonneg ..)) (apply_nonneg ..)) (apply_nonneg ..)) ?_ n
  refine add_le_add (add_le_add (add_le_add le_rfl (hl x hx he)) (hr x hx hh)) ?_
  refine (scaled ..).trans ?_
  rw [abs_of_pos (inv_pos.mpr hv)]
  exact mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le (mul_pos hc hδ) hu)
    (ht x hx) (apply_nonneg ..) (by positivity)

end Fixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
