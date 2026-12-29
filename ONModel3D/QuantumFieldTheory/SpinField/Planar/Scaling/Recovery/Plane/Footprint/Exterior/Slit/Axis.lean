module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Seam.Thin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Slit.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Sparse.Result
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The slit estimate works in either lattice direction and at every
transverse position. A rounded lattice translation uses one site of
the margin of the column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Slit

open Critical Scaling Filter Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open UniqueCFT.Entropy.Sweep
open Equator.Arm.Opening.Guard (Column Flat spot coordinate_le swap)
open Stress.Fixed.Construction.Displacement
open scoped Topology

private def turn : Circle := ⟨Complex.I,by
  change Complex.I ∈ Metric.sphere (0:ℂ) 1
  rw [Metric.mem_sphere,dist_zero_right,Complex.norm_I]⟩

private def frame (q : Fin 2) : Circle × ℂ := (![1,turn] q,0)

private def center (q : Fin 2) (c : ℝ) : ℝ := ![c,-c] q

private theorem frame_cell (q : Fin 2) : (frame q).2 ∈ UniqueCFT.Entropy.Sweep.cell := by
  rw [mem_cell]
  norm_num [frame]

private theorem coordinates (q : Fin 2) (x : Site) (c : ℝ) :
    |(spot (frame q) x).re - center q c| = |(x q.succ:ℝ)-c| ∧
    |(spot (frame q) x).im| = |(x (1-q).succ:ℝ)| := by
  fin_cases q
  · change |(((1:ℂ) * (embed ![x 1,x 2]+0)).re)-c| = |(x 1:ℝ)-c| ∧
      |((1:ℂ) * (embed ![x 1,x 2]+0)).im| = |(x 2:ℝ)|
    simp [embed_re,embed_im]
  change |(Complex.I * (embed ![x 1,x 2]+0)).re - -c| = |(x 2:ℝ)-c| ∧
    |(Complex.I * (embed ![x 1,x 2]+0)).im| = |(x 1:ℝ)|
  simp [Complex.mul_re,Complex.mul_im,embed_re,embed_im,abs_sub_comm]
  rw [sub_eq_neg_add]

theorem axis {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (ha : Vanishing a) {M d ε : ℝ}
    (hM : 0 ≤ M) (hd : 0 < d) (hε : 0 < ε) :
    ∃ b > (0:ℝ), ∀ᶠ i in atTop, ∀ (q : Fin 2) (J K P : Finset Site) (c : ℝ),
      Flat J → Flat P →
      (∀ x ∈ P, |location (a i) x q.succ-c| ≤ b ∧ |location (a i) x (1-q).succ| ≤ M) →
      (∀ x : Site, x 0 = 0 → ∀ y ∈ P, (a i).val*‖x-y‖ ≤ d →
        x ∈ J ∨ |location (a i) x q.succ-c| ≤ b) →
      (∀ x ∈ P, ∀ y ∈ K, d ≤ (a i).val*‖x-y‖) →
      Report.Layer.cmi ν J K P ≤ ε := by
  let R := M+d+1
  have hR : 0 < R := by unfold R; linarith only [hM,hd]
  have hsl := Equator.Arm.Opening.Guard.slit hν (Equator.Arm.Opening.Guard.dense hν)
  obtain ⟨w,hw,hW⟩ := hsl (d/R) ε (div_pos hd hR) hε
  let b := w*R/2
  have hb : 0 < b := by unfold b; positivity
  have ha' : Tendsto (fun i => (a i).val) atTop (𝓝 0) := ha
  have hr := (Seam.inverse_mesh ha').const_mul_atTop hR
  refine ⟨b,hb,?_⟩
  filter_upwards [hr.eventually hW,ha'.eventually_le_const hb,ha'.eventually_le_const zero_lt_one]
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
  rw [swap ν J K P,← Centered.translated_cmi hν u J P K]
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Slit
end
