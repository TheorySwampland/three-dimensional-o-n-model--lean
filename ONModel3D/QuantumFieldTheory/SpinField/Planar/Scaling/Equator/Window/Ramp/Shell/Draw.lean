module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Choose a single dyadic sampling grid for the whole height
interval. Its resolution and the two avoidance exponents do not
depend on the number of shells, on their widths, or on the volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open Filter Finset StatisticalMechanics MeasureTheory
open Budget.Plan Budget.Plan.Scale

variable {ν : Channel.State} {n B q p s J : ℕ} {M δ m α C : ℝ}

structure Draw (g : Problem n M δ m B) (hδ : 0 < δ) (i : Fin n) (ν : Channel.State)
    (a : Reserve α J) (C : ℝ) (p q s : ℕ) where
  j : ℕ
  t : Grid ν g.R (ratio g.R j)
  alignment : t.Matches a C j
  selected : Selected ν α C g.L g.R j
  small : ratio g.R j ^ s ≤ B
  width : 1/(g.coreGap hδ i).width ≤ ratio g.R j ^ t.β
  avoids : g.Avoids hδ i ν (t.law (t.U (g.coreGap hδ i) g.J))
    (t.A (t.U (g.coreGap hδ i) g.J)) q p 2

theorem draws (ht : Current.BoundedTwist) (h : Growth ν α C) (a : Reserve α J)
    (hh : 0 < step J) (hf : step J ≤ epsilon α) (p s : ℕ)
    (htr : ∀ K, a.transits ν K) :
    ∃ q : ℕ, ∀ {δ : ℝ} (hδ : 0 < δ), ∀ᶠ m : ℝ in atTop, ∀ᶠ B : ℕ in atTop,
      ∀ {n : ℕ} {M : ℝ} (g : Problem n M δ m B) (i : Fin n),
        Nonempty (Draw g hδ i ν a C p q s) := by
  obtain ⟨q,hq⟩ := h.interval s
  let K := Bridge.exponent p (q*4+2)
  refine ⟨q*4, ?_⟩
  intro δ hδ
  obtain ⟨z,hz⟩ := eventually_atTop.mp
    ((prepare ht h a hh hf K 343 (htr K)).and
      ((eventually_ge_atTop (((343:ℕ):ℝ)+343)).and
        ((tendsto_rpow_atTop a.width).eventually_ge_atTop (1/(δ/3)))))
  filter_upwards [hq,eventually_ge_atTop z,eventually_ge_atTop 1] with m he hm hm'
  filter_upwards [he] with B hr
  intro n M g i
  obtain ⟨j,hj,hb,hs⟩ := hr g.R g.unit_le _ g.lower g.upper
  have hn := g.lower.trans hj.lower
  obtain ⟨hp,hl,hw⟩ := hz _ (hm.trans hn)
  obtain ⟨T,hT,hJ⟩ := g.rect
  obtain ⟨h₀,h₁⟩ := g.core_sides hδ i
  obtain ⟨t,hmatches,hwidth,hmean⟩ := hp (i := j)
    (g.coreGap hδ i) (g.corridor hδ i) T hT rfl
      ((div_le_div_of_nonneg_left zero_le_one (by positivity) (g.core_width hδ i)).trans hw)
      h₀ h₁
  have ha := hmean g.Λ g.room
  rw [← hJ] at ha
  exact ⟨⟨j,t,hmatches,hj,hs,hwidth,g.avoids_grid hδ i t hm' hn hl hb ha⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
end
