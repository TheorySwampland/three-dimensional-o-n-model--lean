module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Relation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Seam
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Shape.Turn
import Mathlib.Tactic.LinearCombination

/-! Planar and meridian rotations on the spherical net. A local
change of chart also transports removable seams. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc

open Set Real
open Refined.Latitude (center center_eq inverse_pole center_inverse)
open Refined.Cell (Seam)
open Corner (Rotations rotateSphere)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_mono conjugate_inv)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {M : Set ℂ → VonNeumannAlgebra H} {A E F : Set ℂ} {q : ℝ}

theorem axial_action (h : Rotations G ξ) (c : Circle) :
    ∃ U : Motion H, U G.vacuum = G.vacuum ∧ (∀ T, U (ξ T) = ξ T) ∧
      ∀ A : Set ℂ, IsOpen A → Bornology.IsBounded A →
        conjugate U (planeNet G.net A) = planeNet G.net ((fun z => (c:ℂ)*z) '' A) := by
  let p := Circle.exp (Complex.arg c / 2)
  have he : p*p = c := by unfold p; rw [← Circle.exp_add,add_halves,Circle.exp_arg]
  obtain ⟨U,hU,hξ,hu⟩ := h p 0 (by simp)
  rw [show rotateSphere p 0 = fun z => (c:ℂ)*z from funext fun z => by
    rw [Corner.Shape.spin_zero,he]] at hu
  refine ⟨U,hU,hξ,fun A ho hb => hu _ ho hb ?_ (by simp)⟩
  exact (hb.isCompact_closure.image (continuous_const.mul continuous_id)).isBounded.subset
    (image_mono subset_closure)

theorem center_open (ho : IsOpen A) (hd : ∀ z ∈ A, 2-q*z ≠ 0) : IsOpen (center q '' A) := by
  have he : center q '' A = {z : ℂ | 2-(-q:ℝ)*z ≠ 0} ∩ center (-q) ⁻¹' A := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨inverse_pole (hd _ hy),by rw [mem_preimage,center_inverse (hd _ hy)]; exact hy⟩
    intro hz
    exact ⟨_,hz.2,by simpa only [neg_neg] using center_inverse (q := -q) (z := z) hz.1⟩
  rw [he]
  refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_ne_fun (by fun_prop) continuous_const) ho
  intro z hz
  exact ContinuousAt.continuousWithinAt (ContinuousAt.div (by fun_prop) (by fun_prop) hz)

theorem center_bounded (hb : Bornology.IsBounded A)
    (hd : ∀ z ∈ closure A, 2-q*z ≠ 0) : Bornology.IsBounded (center q '' A) := by
  have hc : ContinuousOn (center q) (closure A) := by
    intro z hz
    unfold Refined.Latitude.center
    exact ContinuousAt.continuousWithinAt (ContinuousAt.div (by fun_prop) (by fun_prop) (hd _ hz))
  exact (hb.isCompact_closure.image_of_continuousOn hc).isBounded.subset (image_mono subset_closure)

theorem center_action (h : Rotations G ξ) (q : ℝ) :
    ∃ U : Motion H, U G.vacuum = G.vacuum ∧ (∀ T, U (ξ T) = ξ T) ∧
      ∀ A : Set ℂ, IsOpen A → Bornology.IsBounded A → (∀ z ∈ closure A, 2-q*z ≠ 0) →
        conjugate U (planeNet G.net A) = planeNet G.net (center q '' A) := by
  obtain ⟨U,hU,hξ,hu⟩ := Corner.Angular.spin_action h q 2
  rw [← center_eq] at hu
  refine ⟨U,hU,hξ,fun A ho hb hd => hu _ ho hb (center_bounded hb hd) ?_⟩
  intro z hz he
  apply hd z hz
  rw [Corner.Angular.denom,Complex.ofReal_ofNat] at he
  linear_combination (2:ℂ) * he

theorem remove_image (hM : Seamless M) {f : ℂ → ℂ} {U : Motion H}
    (ha : IsOpen (f '' A)) (hb : Bornology.IsBounded (f '' A))
    (h₁ : conjugate U (M A) = M (f '' A))
    (h₂ : conjugate U (M (A \ E)) = M (f '' (A \ E)))
    (he : ∀ z ∈ A, z ∈ E → f z ∈ F) (hf : Seam M F) : M A = M (A \ E) := by
  have hu : conjugate U (M A) ≤ conjugate U (M (A \ E)) := by
    rw [h₁,h₂,hf.remove ha hb]
    apply hM.planar.isotone
    rintro _ ⟨⟨z,hz,rfl⟩,hn⟩
    exact ⟨z,⟨hz,fun h => hn (he _ hz h)⟩,rfl⟩
  refine le_antisymm ?_ (hM.planar.isotone sdiff_subset)
  simpa only [conjugate_inv] using conjugate_mono U⁻¹ hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc
end
