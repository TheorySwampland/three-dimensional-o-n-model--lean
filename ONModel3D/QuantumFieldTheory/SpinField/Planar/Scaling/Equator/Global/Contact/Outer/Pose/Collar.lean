module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Region
import Mathlib.Tactic.FinCases

/-! Choose rectangular collars in the frame of the limiting angle and
use their rotated images for the physical site selections. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Set Critical UniqueCFT.Entropy
open Recovery.Plane.Contact (collarInner collarOuter collarRegion collarInner_window collarOuter_window
  collarOuter_isOpen exceptional exists_rectangular_parameter)

theorem sites_mono {F P : Set ℂ} (hP : Sweep.Window P) (hFP : F ⊆ P)
    (t : ℕ → ℝ) (ω : ℕ → Circle × ℂ) (i : ℕ) : sites t ω F i ⊆ sites t ω P i :=
  Sweep.sites_mono (hP.magnify (Real.exp_pos _)).bounded (image_mono hFP) (ω i)

theorem sites_disjoint {P Q : Set ℂ} (hP : Sweep.Window P) (hQ : Sweep.Window Q)
    (hd : Disjoint P Q) (t : ℕ → ℝ) (ω : ℕ → Circle × ℂ) (i : ℕ) :
    Disjoint (sites t ω P i) (sites t ω Q i) :=
  Sweep.sites_disjoint (hP.magnify (Real.exp_pos _)) (hQ.magnify (Real.exp_pos _))
    (disjoint_image_of_injective (smul_right_injective ℂ (Real.exp_ne_zero _)) hd) (ω i)

private theorem window_preimage (θ : Circle) {U : Set ℂ} (hU : Sweep.Window U) :
    Sweep.Window (rotation θ ⁻¹' U) :=
  ⟨hU.measurable.preimage (rotation θ).continuous.measurable,
    (rotation θ).isometry.antilipschitzWith.isBounded_preimage hU.bounded⟩

private theorem window_image (θ : Circle) {U : Set ℂ} (hU : Sweep.Window U) :
    Sweep.Window (rotation θ '' U) := by
  refine ⟨?_,(rotation θ).isometry.lipschitzWith.isBounded_image hU.bounded⟩
  change MeasurableSet ((rotation θ).toHomeomorph '' U)
  rw [← (rotation θ).toHomeomorph.preimage_symm]
  exact hU.measurable.preimage (rotation θ).toHomeomorph.symm.continuous.measurable

/-- All six observation regions are regular in the unrotated coordinates. The
rotated inner and outer windows fit the specified physical windows. -/
theorem rotated_collar (μ : FieldLaw 2) (θ : Circle) {A B X Y : Set ℂ}
    (hA : Sweep.Window A) (hB : Sweep.Window B) (hX : IsOpen X) (hY : IsOpen Y)
    (hi : closure A ⊆ X) (hj : closure B ⊆ Y) (hd : Disjoint (closure X) (closure Y)) :
    ∃ (S T : Finset ℂ) (r q s : ℝ),
      let F := rotation θ '' collarInner S r s
      let G := rotation θ '' collarInner T q s
      let P := rotation θ '' collarOuter S r s
      let Q := rotation θ '' collarOuter T q s
      0 < r ∧ 0 < q ∧ s ∈ Ioo (0:ℝ) 1 ∧
      (∀ i : Fin 6, s ∉ exceptional μ (collarRegion S T r q i)) ∧
      closure A ⊆ F ∧ closure B ⊆ G ∧ closure F ⊆ P ∧ closure G ⊆ Q ∧
      closure P ⊆ X ∧ closure Q ⊆ Y ∧ Disjoint (closure P) (closure Q) ∧
      Sweep.Window F ∧ Sweep.Window G ∧ Sweep.Window P ∧ Sweep.Window Q ∧ IsOpen P ∧ IsOpen Q := by
  let e := (rotation θ).toHomeomorph
  have hi' : closure (e ⁻¹' A) ⊆ e ⁻¹' X := by
    rw [← e.preimage_closure]
    exact preimage_mono hi
  have hj' : closure (e ⁻¹' B) ⊆ e ⁻¹' Y := by
    rw [← e.preimage_closure]
    exact preimage_mono hj
  have hd' : Disjoint (closure (e ⁻¹' X)) (closure (e ⁻¹' Y)) := by
    rw [← e.preimage_closure,← e.preimage_closure]
    exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp hd hx hy
  obtain ⟨S,T,r,q,s,hr,hq,hs,hF,hG,hFP,hGQ,hPX,hQY,hPQ,h₀,h₁,h₂,h₃,h₄,h₅⟩ :=
    exists_rectangular_parameter μ (window_preimage θ hA) (window_preimage θ hB)
      (hX.preimage e.continuous) (hY.preimage e.continuous) hi' hj' hd'
  have hreg (i : Fin 6) : s ∉ exceptional μ (collarRegion S T r q i) := by
    fin_cases i
    exacts [h₀,h₁,h₂,h₃,h₄,h₅]
  have hinner (U V : Set ℂ) (h : closure (e ⁻¹' U) ⊆ V) : closure U ⊆ e '' V := by
    rw [← e.preimage_closure] at h
    calc
      closure U = e '' e ⁻¹' closure U := (image_preimage_eq _ e.surjective).symm
      _ ⊆ e '' V := image_mono h
  have hmiddle (U V : Set ℂ) (h : closure U ⊆ V) : closure (e '' U) ⊆ e '' V := by
    rw [← e.image_closure]
    exact image_mono h
  have houter (U V : Set ℂ) (h : closure U ⊆ e ⁻¹' V) : closure (e '' U) ⊆ V := by
    rw [← e.image_closure]
    rintro _ ⟨x,hx,rfl⟩
    exact h hx
  refine ⟨S,T,r,q,s,hr,hq,hs,hreg,hinner _ _ hF,hinner _ _ hG,hmiddle _ _ hFP,hmiddle _ _ hGQ,
    houter _ _ hPX,houter _ _ hQY,?_,window_image θ (collarInner_window S r s),
    window_image θ (collarInner_window T q s),window_image θ (collarOuter_window S r s),
    window_image θ (collarOuter_window T q s),e.isOpenMap _ (collarOuter_isOpen S r s),
    e.isOpenMap _ (collarOuter_isOpen T q s)⟩
  change Disjoint (closure (e '' collarOuter S r s)) (closure (e '' collarOuter T q s))
  rw [← e.image_closure,← e.image_closure]
  exact disjoint_image_of_injective e.injective hPQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
