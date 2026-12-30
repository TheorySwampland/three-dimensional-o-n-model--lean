module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Position
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation
import ONModel3D.StatisticalMechanics.Lateral.Average

/-! Move the chosen site of a local prediction to a prescribed center in a
finite ambient volume. The comparison reads only the wall of the smaller box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay.Collar

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window
open Infrared.Panel.White Infrared.Panel.White.Tower

private theorem reference_shift {b : Length.Band} {A : Cost} (h : Local b A)
    (r n t p : ℕ) (i : ↥(box n)) (y : Site) :
    (∫ σ, Real.sqrt (A (move y (box (2*t))) (move (y+i.val) (box r)) σ)^(2*p)
      ∂(Spatial.reference b t y).toMeasure) =
      ∫ σ, Real.sqrt (row A r n t i σ)^(2*p) ∂(Spatial.reference b t 0).toMeasure := by
  have hf : Continuous (row A r n t i) := h.continuous _ _
  have he := integral_translate y (Spatial.reference b t y) (hf.sqrt.pow (2*p))
  have hu : translate y (Spatial.reference b t y) = Spatial.reference b t 0 := by
    rw [Spatial.reference, Spatial.reference, centered]
    exact XY.translate_free_volume b y _ XY.aligned
  rw [hu] at he
  simp only [← Lateral.move_move y i.val, h.translate]
  exact he.symm

theorem position_finite (ht : Current.BoundedTwist) (p : ℕ) (hp : 1 ≤ p) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {b : Length.Band} {A : Cost}, Local b A →
      ∀ {r n t R : ℕ}, 1 ≤ r → 2*r ≤ n → n ≤ t → 3*t ≤ R → ∀ (i : ↥(box n))
        (o : Site) {Λ : Finset Site}, move o (box (128*R)) ⊆ Λ → ∀ ξ : SpinConfiguration 2,
        (∫ σ, (A (move o (box R)) (move o (box r)) σ)^p ∂(volumeLaw b Λ 0 ξ).toMeasure) ≤
          M * ∫ σ, Real.sqrt (row A r n t i σ)^(2*p) ∂(Spatial.reference b t 0).toMeasure := by
  obtain ⟨M,hM,hm⟩ := Stress.Fixed.Construction.WallGate.heatedPinning ht
  refine ⟨max 1 M,le_max_left ..,?_⟩
  intro b A h r n t R hr hn ht hR i o Λ hΛ ξ
  let y := o - i.val
  have hy : y+i.val = o := sub_add_cancel _ _
  have hi : Prediction.gap y o ≤ n :=
    Prediction.gap_le.mpr (hy ▸ (mem_move y i.val).mpr i.property)
  have hc : move o (box r) ⊆ move y (box (2*t)) := Prediction.move_inside (by omega)
  have he : move y (box (2*t)) ⊆ move o (box R) := Prediction.move_inside
    (by rw [Prediction.gap_symm]; omega)
  have hs : neighborhood (move y (box (2*t))) ⊆ move y (box (32*t)) :=
    (Prediction.surround y _).trans (Prediction.move_inside (by rw [Prediction.gap_self]; omega))
  have hbox : move y (box (4*(32*t))) ⊆ Λ :=
    Finset.Subset.trans (Prediction.move_inside (by rw [Prediction.gap_symm]; omega)) hΛ
  have hu : Updates b (move o (box R)) (volumeLaw b Λ 0 ξ) := by
    have hsub := (Prediction.surround o R).trans (Finset.Subset.trans
      (Prediction.move_inside (by rw [Prediction.gap_self]; omega)) hΛ)
    exact updates_iff.mpr (integral_resample_of_interior b hsub 0 ξ)
  let G := A (move y (box (2*t))) (move o (box r))
  have hg : Continuous G := h.continuous _ _
  have hv := weighted (F := A (move o (box R)) (move o (box r)))
    (G := G) (W := fun _ => (1:ℝ)) hu (show 2 ≤ 2*p by omega)
    (h.continuous _ _) hg continuous_const (h.nonneg _ _)
    (fun _ => zero_le_one) (fun _ _ _ => rfl) (h.compare he)
  have hl : DependsOn (fun σ => Real.sqrt (G σ)^(2*p))
      (move y (box (32*t)) : Set Site) := by
    intro σ τ eq
    exact congrArg (fun x => Real.sqrt x ^ (2*p))
      (h.wall hc (fun x hx => eq x (hs (Finset.mem_sdiff.mp hx).1)))
  have ht' : 1 ≤ 32*t := by omega
  have hb := Length.in_band b.property
  have hd := (Spatial.Reference.finite_box b ht' hM (hm b hb.1.le hb.2 _ ht').1 hbox ξ).weaken
    (le_max_right 1 M) _ (hg.sqrt.pow (2*p)) (fun _ => pow_nonneg (Real.sqrt_nonneg _) _) hl
  have ha (σ : SpinConfiguration 2) :
      Real.sqrt (A (move o (box R)) (move o (box r)) σ)^(2*p) =
        (A (move o (box R)) (move o (box r)) σ)^p := by
    rw [pow_mul, Real.sq_sqrt (h.nonneg _ _ _)]
  simp only [mul_one,ha] at hv
  rw [show 4*(32*t) = 128*t by omega] at hd
  rw [← reference_shift h r n t p i y,hy]
  exact hv.trans hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay.Collar
