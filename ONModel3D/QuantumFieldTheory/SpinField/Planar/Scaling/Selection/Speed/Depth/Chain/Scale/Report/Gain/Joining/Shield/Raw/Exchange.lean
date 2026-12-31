module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Compare

/-! Exchange two reference draws before applying either posterior.
A pointwise swap of the permissible samples and their joint weight
identifies the endpoint law under the two conditional measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open scoped Classical ENNReal ProbabilityTheory

variable {W : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {Λ : Finset Site} {D F : Evidence W} {w v : Weight Λ W}
    {x y : Pattern 2 Λ × W}

abbrev Draw (Λ : Finset Site) (W : Type) := Pattern 2 Λ × W

structure Exchange (Λ : Finset Site) (W : Type) [MeasurableSpace W] where
  turn : Draw Λ W × Draw Λ W → Draw Λ W × Draw Λ W
  back : Function.Involutive turn
  preserves : MeasurePreserving turn ((base Λ W).prod (base Λ W)) ((base Λ W).prod (base Λ W))

namespace Exchange

variable {A : Type} {a : Draw Λ W → A} {t : Exchange Λ W}

def permitted (D F : Evidence W) (x y : Draw Λ W) (p : Draw Λ W × Draw Λ W) : Prop :=
  D.code x.2 p.1.2 ∧ F.code y.2 p.2.2

def Trades (t : Exchange Λ W) (w v : Weight Λ W) (D F : Evidence W) (x y : Draw Λ W)
    (a : Draw Λ W → A) : Prop :=
  ∀ p, permitted D F x y p →
    permitted D F x y (t.turn p) ∧
    w.value (pin D.pins x (t.turn p).1) * v.value (pin F.pins y (t.turn p).2) =
      w.value (pin D.pins x p.1) * v.value (pin F.pins y p.2) ∧
    a (pin D.pins x (t.turn p).1) = a (pin F.pins y p.2)

omit [Fintype W] [MeasurableSingletonClass W] in
theorem Trades.conserve (h : t.Trades w v D F x y a)
    (p : Draw Λ W × Draw Λ W) (g : Draw Λ W → ℝ≥0∞)
    (hg : ∀ x y, a x = a y → g x = g y) :
    w.chance D x (t.turn p).1 * v.chance F y (t.turn p).2 * g (pin D.pins x (t.turn p).1) =
      w.chance D x p.1 * v.chance F y p.2 * g (pin F.pins y p.2) := by
  have hz (p) (hp : ¬ permitted D F x y p) : w.chance D x p.1 * v.chance F y p.2 = 0 := by
    by_cases hd : D.code x.2 p.1.2
    · have hf : ¬ F.code y.2 p.2.2 := fun he => hp ⟨hd,he⟩
      simp [Weight.chance,Weight.piece,hf]
    simp [Weight.chance,Weight.piece,hd]
  by_cases hp : permitted D F x y p
  · obtain ⟨hq,he,ha⟩ := h p hp
    rw [hg _ _ ha]
    simp only [Weight.chance,Weight.piece,hq.1,hq.2,hp.1,hp.2,ite_true]
    rw [mul_mul_mul_comm _ _ (v.mass F y)⁻¹,mul_mul_mul_comm _ (w.value _) (v.mass F y)⁻¹,he]
  have hq : ¬ permitted D F x y (t.turn p) :=
    fun he => hp ((t.back p) ▸ (h _ he).1)
  rw [hz _ hp,hz _ hq,zero_mul,zero_mul]

theorem Trades.test (h : t.Trades w v D F x y a)
    (g : Draw Λ W → ℝ≥0∞) (hm : Measurable g)
    (hg : ∀ x y, a x = a y → g x = g y) :
    (∫⁻ z, g z ∂w.posterior D x) = ∫⁻ z, g z ∂v.posterior F y := by
  let f := fun p : Draw Λ W × Draw Λ W =>
    w.chance D x p.1 * v.chance F y p.2 * g (pin D.pins x p.1)
  have hd : Measurable (w.chance D x) :=
    (w.measurable_chance D).comp (measurable_const.prodMk measurable_id)
  have hf : Measurable (v.chance F y) :=
    (v.measurable_chance F).comp (measurable_const.prodMk measurable_id)
  have he (I : Finset Site) (z : Draw Λ W) : Measurable (fun u => g (pin I z u)) :=
    hm.comp ((measurable_pin I).comp (measurable_const.prodMk measurable_id))
  have hb : Measurable f :=
    ((hd.comp measurable_fst).mul (hf.comp measurable_snd)).mul ((he _ _).comp measurable_fst)
  have hs := t.preserves.lintegral_comp hb
  rw [w.read D hm,v.read F hm]
  calc
    _ = ∫⁻ p, f p ∂(base Λ W).prod (base Λ W) := by
      have hu := lintegral_prod_mul (μ := base Λ W) (ν := base Λ W)
        (hd.mul (he D.pins x)).aemeasurable hf.aemeasurable
      rw [v.total,mul_one] at hu
      exact hu.symm.trans (lintegral_congr fun _ => mul_right_comm ..)
    _ = _ := by
      rw [← hs]
      have hu := lintegral_prod_mul (μ := base Λ W) (ν := base Λ W)
        hd.aemeasurable (hf.mul (he F.pins y)).aemeasurable
      rw [w.total,one_mul] at hu
      exact (lintegral_congr fun p => (h.conserve p g hg).trans (mul_assoc ..)).trans hu

theorem Trades.compare (h : t.Trades w v D F x y a) :
    Frontier.Compare (w.posterior D x) (v.posterior F y) a 0 := by
  intro f hf he
  rw [add_zero,integral_eq_lintegral_of_nonneg_ae (.of_forall hf.lower)
    hf.measurable.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hf.lower) hf.measurable.aestronglyMeasurable]
  exact le_of_eq (congrArg ENNReal.toReal
    (h.test _ hf.measurable.ennreal_ofReal fun x y ha => congrArg _ (he x y ha)))

end Exchange

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
