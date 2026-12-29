module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Reference.Finite

/-! Compare the moment at the origin with the reading at any chosen
site of the inner box. Both updates use the temperature of the full law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window

theorem position (ht : Current.BoundedTwist) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {b : Length.Band} {A : Cost}, Local b A →
      ∀ {r n t R : ℕ}, 1 ≤ r → 2*r ≤ n → n ≤ t → 3*t ≤ R → ∀ i : ↥(box n),
        (∫ σ, (A (box R) (box r) σ)^p ∂(XY.freeState b).toMeasure) ≤
          C * ∫ σ, Real.sqrt (row A r n t i σ)^(2*p) ∂(Spatial.reference b t 0).toMeasure := by
  obtain ⟨C,hC,hD⟩ := Spatial.Reference.domination ht
  refine ⟨C,hC,?_⟩
  intro b A h r n t R hr hn ht hR i
  have hi : i.val ∈ move 0 (box n) := by rw [centered]; exact i.property
  have hc : move i.val (box r) ⊆ box (2*t) := by
    rw [← centered (2*t)]
    exact Prediction.move_inside ((Nat.add_le_add_right (Prediction.gap_le.mpr hi) r).trans (by omega))
  have he : box (2*t) ⊆ move i.val (box R) := by
    rw [← centered (2*t)]
    apply Prediction.move_inside
    rw [Prediction.gap_symm]
    exact (Nat.add_le_add_right (Prediction.gap_le.mpr hi) _).trans (by omega)
  have hs : neighborhood (box (2*t)) ⊆ move 0 (box (32*t)) := by
    rw [← centered (2*t)]
    exact (Prediction.surround 0 _).trans
      (Prediction.move_inside (by rw [Prediction.gap_self]; omega))
  have hu := inRegion_of_gibbs (free_isGibbs (XY.freeState_free (Length.in_band b.property).1.le))
    (move i.val (box R)) _ (Finset.Subset.refl _)
  have hv := weighted (F := A (move i.val (box R)) (move i.val (box r)))
    (G := row A r n t i) (W := fun _ => (1:ℝ)) hu (show 2 ≤ 2*p by omega)
    (h.continuous _ _) (h.continuous _ _) continuous_const (h.nonneg _ _)
    (fun _ => zero_le_one) (fun _ _ _ => rfl) (h.compare he)
  have hl : DependsOn (fun σ => Real.sqrt (row A r n t i σ)^(2*p))
      (move 0 (box (32*t)) : Set Site) := by
    intro σ τ eq
    exact congrArg (fun x => Real.sqrt x ^ (2*p))
      (h.wall hc (fun x hx => eq x (hs (Finset.mem_sdiff.mp hx).1)))
  have hf : Continuous (row A r n t i) := h.continuous _ _
  have hd := hD b 0 t (by omega) _ (hf.sqrt.pow (2*p))
    (fun σ => pow_nonneg (Real.sqrt_nonneg _) _) hl
  have ha (σ : SpinConfiguration 2) :
      Real.sqrt (A (move i.val (box R)) (move i.val (box r)) σ)^(2*p) =
        (A (box R) (box r) (shift i.val σ))^p := by
    rw [h.translate, pow_mul, Real.sq_sqrt (h.nonneg _ _ _)]
  refine (Shift.integral b i.val (f := fun σ => A (box R) (box r) σ ^ p)
    ((h.continuous _ _).pow p)).symm.trans_le ?_
  simp only [mul_one,ha] at hv
  exact hv.trans hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
end
