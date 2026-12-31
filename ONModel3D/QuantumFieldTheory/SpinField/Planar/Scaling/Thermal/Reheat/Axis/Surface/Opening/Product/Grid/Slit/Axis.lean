module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Removal.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Slit.Axis
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Removal.Cost
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Slit.Axis

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Use the thin-column estimate at one fixed magnification in either coordinate direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Slit

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open Equator.Contact.Outer.Multiply.Grid.Slit
open Equator.Arm.Opening.Guard (Flat Column spot)
open Planar.Stress.Fixed.Gap.Report (Test)
open scoped Topology

/-- A flat strip of sufficiently small width has small conditional cost
against all flat or nonflat records at a fixed positive distance. -/
theorem axis {B : ℕ → Band} {l : Filter ℕ} {a : ℕ → Spacing}
    (hs : Guard.Thin)
    (ha : Tendsto (fun i => (a i).val) l (𝓝 0))
    (hmass : Tendsto (fun i => (a i).val⁻¹ * Thermal.m (B i)) l (𝓝 0)) {M d ε : ℝ}
    (hM : 0 ≤ M) (hd : 0 < d) (hε : 0 < ε) :
    ∃ b > (0:ℝ), ∀ᶠ i in l, ∀ (q : Fin 2) (J K P : Finset Site) (c : ℝ),
      Flat P →
      (∀ x ∈ P, |(a i).val*(x q.succ:ℝ)-c| ≤ b ∧ |(a i).val*(x (1-q).succ:ℝ)| ≤ M) →
      (∀ x ∈ P, ∀ y ∈ J ∪ K, d ≤ (a i).val*‖x-y‖) →
      Guard.information (B i) J K P ≤ ε := by
  let R := M+1
  have hR : 0 < R := by dsimp only [R]; linarith only [hM]
  obtain ⟨w,hw,hW⟩ := hs (d/R) ε (div_pos hd hR) hε
  let b := w*R/2
  have hb : 0 < b := by unfold b; positivity
  have hr := (Recovery.Plane.Seam.inverse_mesh ha).const_mul_atTop hR
  have hmr : Tendsto (fun i => R*(a i).val⁻¹ * Thermal.m (B i)) l (𝓝 0) := by
    simpa only [mul_assoc,mul_zero] using hmass.const_mul R
  refine ⟨b,hb,?_⟩
  filter_upwards [hW.along hr hmr,ha.eventually_le_const hb,ha.eventually_le_const zero_lt_one]
    with i hi hbi h₁i q J K P c hP hbox hsep
  have hdis : Disjoint P (J ∪ K) := Finset.disjoint_left.mpr fun x hx hy => by
    have h := hsep x hx x hy
    rw [sub_self,norm_zero,mul_zero] at h
    exact hd.not_ge h
  refine (Opening.Removal.conditional_le_joint (B i) hdis).trans ?_
  let A := (a i).val
  have hA : 0 < A := (a i).property
  obtain ⟨u,hu,hshift⟩ := Equator.Arm.Opening.Guard.Shift.lattice_near (frame q)
    (-(center q (c/A) : ℂ))
  have hflat : Flat (move u P) := by
    intro z hz
    obtain ⟨x,rfl⟩ := (Equiv.addLeft u).surjective z
    change u 0 + x 0 = 0
    rw [hu,hP x ((mem_move u x).mp hz),add_zero]
  have hfit (x : Site) (hx : |(a i).val*(x q.succ:ℝ)-c| ≤ b)
      (ht : |(a i).val*(x (1-q).succ:ℝ)| ≤ M) :
      spot (frame q) (u+x) ∈ Column w (R*A⁻¹) := by
    have h := hshift x
    rw [add_comm x u] at h
    have hRe := (Complex.abs_re_le_norm _).trans h
    have hIm := (Complex.abs_im_le_norm _).trans h
    simp only [Complex.sub_re,Complex.neg_re,Complex.ofReal_re] at hRe
    simp only [Complex.sub_im,Complex.neg_im,Complex.ofReal_im,neg_zero,sub_zero] at hIm
    have hX : |(x q.succ:ℝ)-c/A| ≤ b/A := by
      apply (le_div_iff₀' hA).mpr
      calc
        _ = |A*((x q.succ:ℝ)-c/A)| := by rw [abs_mul,abs_of_pos hA]
        _ = |A*(x q.succ:ℝ)-c| := by
          have hcancel : A*(c/A) = c := by field_simp
          rw [mul_sub,hcancel]
        _ ≤ b := hx
    have hY : |(x (1-q).succ:ℝ)| ≤ M/A := by
      apply (le_div_iff₀' hA).mpr
      calc
        _ = |A*(x (1-q).succ:ℝ)| := by rw [abs_mul,abs_of_pos hA]
        _ ≤ M := ht
    have hcoord := coordinates q x (c/A)
    constructor
    · calc
        _ = |((spot (frame q) (u+x)).re - (spot (frame q) x).re - -center q (c/A)) +
            ((spot (frame q) x).re - center q (c/A))| := by congr 1; ring
        _ ≤ 1+b/A := (abs_add_le _ _).trans (add_le_add hRe (hcoord.1.trans_le hX))
        _ ≤ w*(R*A⁻¹) := by
          rw [← div_eq_mul_inv,← mul_div_assoc]
          apply (le_div_iff₀ hA).mpr
          rw [add_mul,one_mul,div_mul_cancel₀ _ hA.ne']
          have hh : A ≤ b := hbi
          dsimp only [b] at hh ⊢
          linarith only [hh]
    · calc
        _ = |((spot (frame q) (u+x)).im - (spot (frame q) x).im) + (spot (frame q) x).im| := by congr 1; ring
        _ ≤ 1+M/A := (abs_add_le _ _).trans (add_le_add hIm (hcoord.2.trans_le hY))
        _ ≤ 2*(R*A⁻¹) := by
          rw [← div_eq_mul_inv,← mul_div_assoc]
          apply (le_div_iff₀ hA).mpr
          rw [add_mul,one_mul,div_mul_cancel₀ _ hA.ne']
          have h' : A ≤ 1 := h₁i
          unfold R
          linarith only [h',hM]
  have he := hi (frame q) (frame_cell q) (move u P) (move u (J ∪ K)) hflat
    (fun z hz => by
      obtain ⟨x,rfl⟩ := (Equiv.addLeft u).surjective z
      obtain ⟨hx,ht⟩ := hbox x ((mem_move u x).mp hz)
      exact hfit x hx ht) ?_
  · rw [← Guard.translated_cmi (B i) u ∅ P (J ∪ K)]
    simpa only [show move u (∅ : Finset Site) = ∅ by simp [move]] using he
  · intro x hx y hy
    obtain ⟨x',rfl⟩ := (Equiv.addLeft u).surjective x
    obtain ⟨y',rfl⟩ := (Equiv.addLeft u).surjective y
    change d/R*(R*A⁻¹) ≤ ‖u+x'-(u+y')‖
    rw [add_sub_add_left_eq_sub,show d/R*(R*A⁻¹) = d/A by field_simp]
    exact (div_le_iff₀' hA).mpr (hsep x' ((mem_move u x').mp hx) y' ((mem_move u y').mp hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Slit
end
