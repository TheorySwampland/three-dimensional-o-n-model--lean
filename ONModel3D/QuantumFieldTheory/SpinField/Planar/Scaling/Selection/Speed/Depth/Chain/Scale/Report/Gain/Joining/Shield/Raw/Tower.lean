module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Posterior

/-! Nested posterior updates agree at every pin value. The proof
exchanges the two independent inputs off the larger set of pins,
so the two normalizing factors are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open scoped Classical ENNReal ProbabilityTheory

variable {W : Type} {Λ : Finset Site}

variable [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]

namespace Weight

variable (w : Weight Λ W) {D F : Evidence W}

def joint (D F : Evidence W) (x u v : (Pattern 2 Λ × W)) :=
  w.chance D x u * w.chance F (pin D.pins x u) v

omit [Fintype W] [MeasurableSingletonClass W] in
theorem joint_swap (h : D.Adds F) (x u v : (Pattern 2 Λ × W)) :
    w.joint D F x (pin F.pins u v) (pin F.pins v u) = w.joint D F x u v := by
  have first : pin D.pins x (pin F.pins u v) = pin F.pins (pin D.pins x u) v :=
    (pin_twice h.1 x u v).symm
  have second : pin F.pins (pin D.pins x (pin F.pins u v)) (pin F.pins v u) =
      pin D.pins x u := by
    rw [pin_twice h.1,pin_back]
  by_cases he : F.code u.2 v.2
  · have hh : F.same (pin D.pins x u) (pin D.pins x (pin F.pins u v)) := by
      rw [first]
      exact Evidence.holds he
    have hm : w.mass F (pin D.pins x (pin F.pins u v)) = w.mass F (pin D.pins x u) := by
      rw [mass,mass,w.piece_same F hh]
    have hd : D.code x.2 v.2 ↔ D.code x.2 u.2 :=
      ⟨fun e => D.equiv.trans e (D.equiv.symm (h.2 _ _ he)),
       fun e => D.equiv.trans e (h.2 _ _ he)⟩
    unfold joint chance
    rw [hm]
    unfold piece
    rw [second,first]
    change (_ * (if D.code x.2 v.2 then _ else _)) *
      (_ * (if F.code v.2 u.2 then _ else _)) = _ * (_ * (if F.code u.2 v.2 then _ else _))
    simp only [hd,he,F.equiv.symm he,ite_true]
    split <;> first | ac_rfl | simp
  have he' : ¬ F.code v.2 u.2 := fun e => he (F.equiv.symm e)
  simp [joint,chance,piece,pin,he,he']

theorem flow (h : D.Adds F) (x : (Pattern 2 Λ × W)) (f : (Pattern 2 Λ × W) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u, ∫⁻ v, w.joint D F x u v * f (pin F.pins (pin D.pins x u) v)
      ∂base Λ W ∂base Λ W) =
    ∫⁻ u, ∫⁻ v, w.joint D F x u v * f (pin D.pins x u) ∂base Λ W ∂base Λ W := by
  let g := fun p : (Pattern 2 Λ × W) × (Pattern 2 Λ × W) => w.joint D F x p.1 p.2 * f (pin D.pins x p.1)
  have hm : Measurable g := by
    have hp : Measurable (fun p : (Pattern 2 Λ × W) × (Pattern 2 Λ × W) => pin D.pins x p.1) :=
      (measurable_pin _).comp (measurable_const.prodMk measurable_fst)
    exact (((w.measurable_chance D).comp (measurable_const.prodMk measurable_fst)).mul
      ((w.measurable_chance F).comp (hp.prodMk measurable_snd))).mul (hf.comp hp)
  have hs := exchange_preserving (Λ := Λ) (W := W) F.pins
  have hi := hs.lintegral_comp hm
  refine Eq.trans ?_ ((lintegral_prod _ (hm.comp hs.measurable).aemeasurable).symm.trans
    (hi.trans (lintegral_prod _ hm.aemeasurable)))
  exact lintegral_congr fun u => lintegral_congr fun v => by
    change _ = w.joint D F x (pin F.pins u v) (pin F.pins v u) * f (pin D.pins x (pin F.pins u v))
    rw [w.joint_swap h,pin_twice h.1]

theorem measurable_at (F : Evidence W) (z : Pattern 2 Λ × W) :
    Measurable (w.chance F z) :=
  (w.measurable_chance F).comp (measurable_const.prodMk measurable_id)

theorem measurable_event (F : Evidence W) (z : Pattern 2 Λ × W)
    {s : Set (Pattern 2 Λ × W)} (hs : MeasurableSet s) :
    Measurable (fun v => w.chance F z v * s.indicator 1 (pin F.pins z v)) := by
  have hp : Measurable (pin F.pins z) :=
    (measurable_pin _).comp (measurable_const.prodMk measurable_id)
  exact (w.measurable_at F z).mul ((measurable_one.indicator hs).comp hp)

theorem left_flow (D F : Evidence W) (x u : Pattern 2 Λ × W)
    {s : Set (Pattern 2 Λ × W)} (hs : MeasurableSet s) :
    w.chance D x u * w.row F (pin D.pins x u) s =
      ∫⁻ v, w.joint D F x u v * s.indicator 1 (pin F.pins (pin D.pins x u) v) ∂base Λ W := by
  have hh := w.measurable_event F (pin D.pins x u) hs
  rw [w.row_apply F hs]
  simp only [joint,mul_assoc]
  exact (lintegral_const_mul (μ := base Λ W) (w.chance D x u) hh).symm

theorem right_flow (D F : Evidence W) (x u : Pattern 2 Λ × W) (c : ℝ≥0∞) :
    (∫⁻ v, w.joint D F x u v * c ∂base Λ W) = w.chance D x u * c := by
  have hc := w.measurable_at F (pin D.pins x u)
  unfold joint
  have he : Measurable (fun v => w.chance D x u * w.chance F (pin D.pins x u) v) :=
    (measurable_const (a := w.chance D x u)).mul hc
  rw [lintegral_mul_const c he,lintegral_const_mul (w.chance D x u) hc,w.total,mul_one]

theorem tower (h : D.Adds F) : w.posterior F ∘ₖ w.posterior D = w.posterior D := by
  ext x s hs
  have hg : Measurable (fun u => w.posterior F u s) := (w.posterior F).measurable_coe hs
  refine (Kernel.comp_apply' _ _ _ hs).trans ((w.read D hg x).trans ?_)
  refine (lintegral_congr fun u => w.left_flow D F x u hs).trans ?_
  refine (w.flow h x (s.indicator 1) (measurable_one.indicator hs)).trans ?_
  exact (lintegral_congr fun u => w.right_flow D F x u _).trans (w.row_apply D hs x).symm

end Weight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
