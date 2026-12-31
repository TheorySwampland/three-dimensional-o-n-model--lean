module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Screening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Canonical
import Mathlib.Tactic.Positivity

/-! Fix the lattice cutoff and the final exponent before the radius,
then the restart depth from the global bounds of one experiment.
This gives the three simultaneous inputs of the raw comparison
on every volume beyond that depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Filter
open Growth.Private (Volume)
open Raw (Evidence Probe)
open Real (exp)

namespace Physical

theorem as_record {W : Type} {D : Evidence W} (h : D.pins = ∅) :
    D = Evidence.record D.represent.choose := by
  have hh : D.code = (Evidence.record D.represent.choose).code := by
    funext x y
    apply propext
    change D.code x y ↔ D.represent.choose y = D.represent.choose x
    constructor
    · exact fun he => (D.represent.choose_spec.2 x y he).symm
    intro he
    have hy := D.represent.choose_spec.1 y
    rw [he] at hy
    exact D.equiv.trans (D.represent.choose_spec.1 x) (D.equiv.symm hy)
  have hp : D.pins = (Evidence.record D.represent.choose).pins := h
  generalize Evidence.record D.represent.choose = E at hh hp ⊢
  cases D
  cases E
  cases hp
  cases hh
  rfl

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem uniform (hν : IsFreeBoundaryState betaChi ν) :
    ∃ r₀ : ℕ, ∃ s ∈ Set.Ioo (0:ℝ) 1, ∀ {b χ D : ℝ}, 0 < b → 0 < χ → χ ≤ 1 → 0 ≤ D →
      ∀ᶠ R : ℕ in atTop, ∀ {l r : ℝ}, 0 < l → 0 < r → ∀ M W V : ℕ, ∃ N : ℕ,
      ∀ {B U T Y : Type} [Fintype B] [Fintype U] [Fintype Y] [MeasurableSpace Y]
        [MeasurableSingletonClass Y] {m d : ℕ}
        (A : Volume ν B U m)
        [MeasurableSpace.CountableOrCountablyGenerated
          (Pattern 2 A.region × A.State) (Pattern 2 A.region × A.State)]
        {L : Layout T} {P : T → Probe A.region A.State} {θ : ℝ} {f : T → A.State → Y}
        (C : T → Finset (Finset T)),
      A.left = l → A.right = r → L.pivot = M → L.width = W → N ≤ L.last →
      (∀ I : Finset T, (I.filter fun i => L.level i < L.pivot).card ≤ V) →
      Screening A L P f r₀ d θ D χ (exp (-(b*R))) →
      let q := exp (-((R:ℝ)^s/2))
      Reserve L A.weight.law A.base.law q (r/l) V ∧
      Deep (Raw.survey P θ C) L A.weight.law A.base.law (exp (-(b*R))) q ∧
      Sparse (Raw.survey P θ C) L A.weight.law A.base.law (exp (-(b*R))) q := by
  obtain ⟨r₀,s,hs,h⟩ := priced_scales hν
  refine ⟨r₀,s,hs,?_⟩
  intro b χ D hb hx hu hd
  filter_upwards [h hb hx hd,eventually_gt_atTop 0] with R hR hpos
  obtain ⟨H,z,hp,he,hz,ht⟩ := hR
  intro l r hl hr M W V
  have ha : 0 < (R:ℝ)^s/2 := by positivity
  have hq := Real.exp_pos (-((R:ℝ)^s/2))
  have hq' := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  obtain ⟨N,hN⟩ := enough_depth hq hq' (div_pos hr hl) M W V
  refine ⟨N,?_⟩
  intro B U T Y _ _ _ _ _ m d A _ L P θ f C h₁ h₂ h₃ h₄ h₅ h₆ h₇
  subst M W l r
  exact ⟨A.tilt.reserve A.base hq hq'.le V h₆ (hN _ h₅),
    h₇.deep hp ((le_add_of_nonneg_right (Real.exp_pos _).le).trans he) hz,
    h₇.sparse hp (Real.exp_pos _).le he ha.le hd hx.le hu ht⟩

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
