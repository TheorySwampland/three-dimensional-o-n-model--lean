module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Path.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Action
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Angular prices for two moving fronts, expressed in physical radial length.
The pressure bounds apply jointly in the reading angle and point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Path

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Incidence (Profile region)

open UniqueCFT.Entropy.Sweep.TwoSided
open Incidence (J W measurable_D measurable_J action)

variable {S : Finset Sweep.Site → ℝ} {T H A B C m p q b N : ℝ} {f : ℝ → ℝ → ℝ}

theorem measurable_read (S : Finset Sweep.Site → ℝ) (T H m A : ℝ)
    (hm : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (fun t z => inside S (J T H m A (f t)) z)) := by
  refine measurable_inside S (K := fun w : ℝ × ℂ => J T H m A (f w.1)) ?_ measurable_snd
  exact (measurable_snd (measurable_D _ _ _)).union
    ((measurableSet_lt measurable_const (Complex.measurable_im.comp measurable_snd)).inter
      ((measurableSet_lt (Complex.measurable_im.comp measurable_snd) measurable_const).inter
        (measurableSet_lt (hm.comp ((measurable_fst.comp measurable_fst).prodMk
          (Complex.measurable_im.comp measurable_snd))) (Complex.measurable_re.comp measurable_snd))))

theorem measurable_straight : Measurable (Function.uncurry straight) := by
  change Measurable (fun w : ℝ × ℝ => w.2 * cot w.1)
  simp only [cot_eq_cos_div_sin]
  fun_prop

theorem measurable_bend (b N : ℝ) : Measurable (Function.uncurry (bend b N)) := by
  change Measurable (fun w : ℝ × ℝ => max (w.2*cot w.1)
    ((w.2*cos (w.1-b)-N*sin b)/sin (w.1-b)))
  exact measurable_straight.max (by fun_prop)

theorem measurable_straight_read (S : Finset Sweep.Site → ℝ) (T H m A : ℝ) :
    Measurable (Function.uncurry (fun t z => inside S (J T H m A (straight t)) z)) :=
  measurable_read S T H m A measurable_straight

theorem measurable_bend_read (S : Finset Sweep.Site → ℝ) (T H m A b N : ℝ) :
    Measurable (Function.uncurry (fun t z => inside S (J T H m A (bend b N t)) z)) :=
  measurable_read S T H m A (measurable_bend b N)

theorem bound (hb : SiteBound S C) (T H m A B : ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) (z : ℂ) :
    |inside S (J T H m A (f t)) z - inside S (J T H m B (f t)) z| ≤ C+C :=
  (abs_sub _ _).trans (add_le_add (inside_bound hb _ _) (inside_bound hb _ _))

theorem straight_action (hs : StripEntropy S C) (hT : 0 < T) (hH : 0 < H) (hAB : A ≤ B)
    (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ π/2) (m : ℝ) :
    W S T H m A B (straight q) - W S T H m A B (straight p) =
      ∫ t in Ioo p q, ∫ l in Ioo 0 (H/sin t), l *
        (inside S (J T H m A (straight t)) (ray t l) -
         inside S (J T H m B (straight t)) (ray t l)) := by
  rw [action hs hT hH hAB (straight_motion hp hpq hq H).path]
  exact straight_integral hp hpq hq hH
    (fun t z => inside S (J T H m A (straight t)) z - inside S (J T H m B (straight t)) z)
    ((measurable_straight_read S T H m A).sub (measurable_straight_read S T H m B))
    (bound hs.site T H m A B straight)

theorem bend_action (hs : StripEntropy S C) (hT : 0 < T) (hHpos : 0 < H) (hAB : A ≤ B)
    (hb : b ∈ Ioc (0:ℝ) (1/100)) (hN : 0 < N) (hH : N ≤ H)
    (hp : 1/10 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1/5) (m : ℝ) :
    (∫ t in Ioo p q, ∫ l in Ioo 0 N, l *
        (inside S (J T H m A (bend b N t)) (ray t l) -
         inside S (J T H m B (bend b N t)) (ray t l))) ≤
      W S T H m A B (bend b N q) - W S T H m A B (bend b N p) := by
  rw [action hs hT hHpos hAB (bend_motion hb hN hp hpq hq H).path]
  refine bend_integral hb hN hH hp hpq hq
    (fun t z => inside S (J T H m A (bend b N t)) z - inside S (J T H m B (bend b N t)) z)
    ((measurable_bend_read S T H m A b N).sub (measurable_bend_read S T H m B b N))
    (bound hs.site T H m A B (bend b N)) ?_
  intro t z
  have hm := (bend_profile H b N t).1
  apply sub_nonneg.mpr
  refine inside_antitone hs.submod hs.site (measurable_J T H m A hm) (measurable_J T H m B hm)
    (union_subset_union ?_ Subset.rfl) z
  intro w hw
  exact ⟨hw.1,hw.2.1,by linarith only [hw.2.2,hAB]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Path
end
