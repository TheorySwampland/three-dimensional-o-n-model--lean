module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Comparison
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Pin the observed angles and integrate the remaining coordinates
against product Haar measure, ising-ii/annulus/twist.md, lines 84–110. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open MeasureTheory PhaseDiagram

variable {I : Type} [Fintype I] [DecidableEq I] {W F : (I → Circle) → ℝ}

def fixAngles (S : Finset I) (a z : I → Circle) (i : I) : Circle :=
  if i ∈ S then a i else z i

omit [Fintype I] in
theorem continuous_fixAngles (S : Finset I) :
    Continuous (fun p : (I → Circle) × (I → Circle) => fixAngles S p.1 p.2) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ S
  · simp only [fixAngles, ite_eq_left hi]
    exact (continuous_apply i).comp continuous_fst
  · simp only [fixAngles, ite_eq_right hi]
    exact (continuous_apply i).comp continuous_snd

theorem fixAngles_preserving (S : Finset I) :
    MeasurePreserving (fun p : (I → Circle) × (I → Circle) => fixAngles S p.1 p.2)
      ((XY.product I).prod (XY.product I)) (XY.product I) := by
  let f (i : I) (q : Circle × Circle) := if i ∈ S then q.1 else q.2
  have hf (i : I) : MeasurePreserving (f i) (XY.uniform.prod XY.uniform) XY.uniform := by
    by_cases hi : i ∈ S
    · simp only [f, ite_eq_left hi]
      exact measurePreserving_fst
    · simp only [f, ite_eq_right hi]
      exact measurePreserving_snd
  have hp := measurePreserving_pi (fun _ => XY.uniform.prod XY.uniform) (fun _ => XY.uniform) hf
  exact hp.comp ((measurePreserving_arrowProdEquivProdArrow Circle Circle I
    (fun _ => XY.uniform) (fun _ => XY.uniform)).symm _)

def pinned (S : Finset I) (W : (I → Circle) → ℝ) (a : I → Circle) : ℝ :=
  ∫ z, W (fixAngles S a z) ∂XY.product I

theorem continuous_pinned (S : Finset I) (hW : Continuous W) : Continuous (pinned S W) :=
  continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := fun a z => W (fixAngles S a z)) isCompact_univ
    (hW.comp (continuous_fixAngles S)).continuousOn (fun _ z _ hz => (hz (Set.mem_univ z)).elim))

theorem pinned_pos (S : Finset I) (hW : Continuous W) (hp : ∀ z, 0 < W z) (a : I → Circle) :
    0 < pinned S W a := by
  have hc : Continuous (fun z => W (fixAngles S a z)) :=
    continuous_curry a (hW.comp (continuous_fixAngles S))
  rw [pinned, integral_pos_iff_support_of_nonneg (fun _ => (hp _).le)
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _)),
    Set.eq_univ_of_forall (s := Function.support (fun z => W (fixAngles S a z)))
      (fun _ => (hp _).ne'), measure_univ]
  exact zero_lt_one

theorem pinned_empty (_hW : Continuous W) (a : I → Circle) :
    pinned ∅ W a = ∫ z, W z ∂XY.product I := by
  have he : fixAngles ∅ a = id := by
    funext z i
    simp [fixAngles]
  simp [pinned, he]

theorem pinned_congr (S : Finset I) (W : (I → Circle) → ℝ) {a b : I → Circle}
    (h : ∀ i ∈ S, a i = b i) : pinned S W a = pinned S W b := by
  have he : fixAngles S a = fixAngles S b := by
    funext z i
    by_cases hi : i ∈ S <;> simp [fixAngles, hi, h]
  rw [pinned, pinned, he]

theorem integral_pinned_one (S : Finset I) (hW : Continuous W) :
    (∫ z, pinned S W z ∂XY.product I) = ∫ z, W z ∂XY.product I := by
  have hp := fixAngles_preserving S
  refine Eq.trans ?_ ((integral_map hp.aemeasurable hW.aestronglyMeasurable).symm.trans
    (congrArg (fun μ => ∫ z, W z ∂μ) hp.map_eq))
  exact (integral_prod _ ((hW.comp (continuous_fixAngles S)).integrable_of_hasCompactSupport
    (.of_compactSpace _))).symm

theorem integral_pinned_eq_one (S : Finset I) (hW : Continuous W)
    (hw : (∫ z, W z ∂XY.product I) = 1) : (∫ z, pinned S W z ∂XY.product I) = 1 :=
  (integral_pinned_one S hW).trans hw

theorem integral_pinned (S : Finset I) (hW : Continuous W) (hF : Continuous F)
    (hdep : ∀ z w, (∀ i ∈ S, z i = w i) → F z = F w) :
    (∫ z, F z * pinned S W z ∂XY.product I) = ∫ z, F z * W z ∂XY.product I := by
  refine Eq.trans ?_ (integral_pinned_one S (hF.fun_mul hW))
  have he (a z : I → Circle) : F (fixAngles S a z) = F a :=
    hdep _ _ fun i hi => ite_eq_left hi
  simp only [pinned, he, integral_const_mul]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
