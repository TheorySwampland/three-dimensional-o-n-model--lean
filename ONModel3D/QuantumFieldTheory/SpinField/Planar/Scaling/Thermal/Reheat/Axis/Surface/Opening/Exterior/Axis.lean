module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Sparse.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Slit.Axis
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Slit.Axis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Translate a narrow window into a coordinate column. The mass
condition survives the fixed magnification of the field of view. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Seam

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Equator.Arm.Opening.Guard (Flat mem_cube)
open Planar.Stress.Fixed.Gap.Report (Test)
open Recovery.Plane.Seam (gap inverse_mesh)
open Finset
open Guard (information swap successive)

open Recovery (location)
open Equator.Arm.Opening.Guard (Column spot coordinate_le)
open Recovery.Plane.Footprint.Exterior.Slit (frame center frame_cell coordinates)
open UniqueCFT.Entropy.Sweep

theorem axis {B : ℕ → Band} {a : ℕ → Spacing}
    (hsl : Guard.Slit) (ha : Vanishing a)
    (hmass : Tendsto (fun i => (a i).val⁻¹ * Thermal.m (B i)) atTop (𝓝 0)) {M d ε : ℝ}
    (hM : 0 ≤ M) (hd : 0 < d) (hε : 0 < ε) :
    ∃ b > (0:ℝ), ∀ᶠ i in atTop, ∀ (q : Fin 2) (J K P : Finset Site) (c : ℝ),
      Flat J → Flat P →
      (∀ x ∈ P, |location (a i) x q.succ-c| ≤ b ∧ |location (a i) x (1-q).succ| ≤ M) →
      (∀ x : Site, x 0 = 0 → ∀ y ∈ P, (a i).val*‖x-y‖ ≤ d →
        x ∈ J ∨ |location (a i) x q.succ-c| ≤ b) →
      (∀ x ∈ P, ∀ y ∈ K, d ≤ (a i).val*‖x-y‖) →
      Guard.information (B i) J K P ≤ ε := by
  let R := M+d+1
  have hR : 0 < R := by unfold R; linarith only [hM,hd]
  obtain ⟨w,hw,hW⟩ := hsl (d/R) ε (div_pos hd hR) hε
  let b := w*R/2
  have hb : 0 < b := by unfold b; positivity
  have ha' : Tendsto (fun i => (a i).val) atTop (𝓝 0) := ha
  have hr := (inverse_mesh ha').const_mul_atTop hR
  have hmr : Tendsto (fun i => R*(a i).val⁻¹ * Thermal.m (B i)) atTop (𝓝 0) := by
    simpa only [mul_assoc,mul_zero] using hmass.const_mul R
  refine ⟨b,hb,?_⟩
  filter_upwards [hW.along hr hmr,ha'.eventually_le_const hb,ha'.eventually_le_const zero_lt_one]
    with i hi hbi h₁i q J K P c hJ hP hbox hnear hsep
  let A := (a i).val
  have hA : 0 < A := (a i).property
  obtain ⟨u,hu,hshift⟩ := Equator.Arm.Opening.Guard.Shift.lattice_near (frame q)
    (-(center q (c/A) : ℂ))
  have hflat {W : Finset Site} (h : Flat W) : Flat (move u W) := by
    intro z hz
    obtain ⟨x,rfl⟩ := (Equiv.addLeft u).surjective z
    have hx := (mem_move u x).mp hz
    change u 0 + x 0 = 0
    rw [hu,h x hx,add_zero]
  have htangent {x y : Site} (hy : y ∈ P) (hxy : A*‖x-y‖ ≤ d) :
      |location (a i) x (1-q).succ| ≤ M+d := by
    have h := (mul_le_mul_of_nonneg_left (coordinate_le x y (1-q).succ) hA.le).trans hxy
    have hz : |location (a i) x (1-q).succ - location (a i) y (1-q).succ| ≤ d := by
      change |A*(x (1-q).succ:ℝ)-A*(y (1-q).succ:ℝ)| ≤ d
      rwa [← mul_sub,abs_mul,abs_of_pos hA]
    have ht := abs_sub_le (location (a i) x (1-q).succ) (location (a i) y (1-q).succ) 0
    simp only [sub_zero] at ht
    exact (ht.trans (add_le_add hz (hbox y hy).2)).trans_eq (add_comm d M)
  have hfit (x : Site) (hx : |location (a i) x q.succ-c| ≤ b)
      (ht : |location (a i) x (1-q).succ| ≤ M+d) :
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
    have hY : |(x (1-q).succ:ℝ)| ≤ (M+d)/A := by
      apply (le_div_iff₀' hA).mpr
      calc
        _ = |A*(x (1-q).succ:ℝ)| := by rw [abs_mul,abs_of_pos hA]
        _ ≤ M+d := ht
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
        _ ≤ 1+(M+d)/A := (abs_add_le _ _).trans (add_le_add hIm (hcoord.2.trans_le hY))
        _ ≤ 2*(R*A⁻¹) := by
          rw [← div_eq_mul_inv,← mul_div_assoc]
          apply (le_div_iff₀ hA).mpr
          rw [add_mul,one_mul,div_mul_cancel₀ _ hA.ne']
          have h' : A ≤ 1 := h₁i
          unfold R
          linarith only [h',hM,hd]
  have hsEq : d/R*(R*A⁻¹) = d/A := by field_simp
  rw [swap (B i) J K P,← Guard.translated_cmi (B i) u J P K]
  refine hi (frame q) (frame_cell q) (move u J) (move u P) (move u K)
    (hflat hJ) (hflat hP) ?_ ?_ ?_
  · intro x hx
    obtain ⟨y,rfl⟩ := (Equiv.addLeft u).surjective x
    have hy := (mem_move u y).mp hx
    exact hfit y (hbox y hy).1 ((hbox y hy).2.trans (le_add_of_nonneg_right hd.le))
  · intro x hx y hy hxy
    obtain ⟨x',rfl⟩ := (Equiv.addLeft u).surjective x
    obtain ⟨y',rfl⟩ := (Equiv.addLeft u).surjective y
    have hy' := (mem_move u y').mp hy
    have hzero : x' 0 = 0 := by change u 0 + x' 0 = 0 at hx; simpa only [hu,zero_add] using hx
    have hxy' : A*‖x'-y'‖ ≤ d := by
      change ‖u+x'-(u+y')‖ ≤ d/R*(R*A⁻¹) at hxy
      rw [add_sub_add_left_eq_sub,hsEq] at hxy
      exact (le_div_iff₀' hA).mp hxy
    exact (hnear x' hzero y' hy' hxy').elim (fun h => Or.inl ((mem_move u x').mpr h))
      (fun h => Or.inr (hfit x' h (htangent hy' hxy')))
  intro x hx y hy
  obtain ⟨x',rfl⟩ := (Equiv.addLeft u).surjective x
  obtain ⟨y',rfl⟩ := (Equiv.addLeft u).surjective y
  change d/R*(R*A⁻¹) ≤ ‖u+x'-(u+y')‖
  rw [add_sub_add_left_eq_sub,hsEq]
  exact (div_le_iff₀' hA).mpr (hsep x' ((mem_move u x').mp hx) y' ((mem_move u y').mp hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Seam
end
