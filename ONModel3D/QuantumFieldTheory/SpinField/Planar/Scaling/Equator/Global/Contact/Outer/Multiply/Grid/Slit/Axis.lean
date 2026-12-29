module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Seam.Thin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Slit.Shift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A thin strip at positive distance from its retained record has small
conditional cost in either coordinate direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Slit

open Critical Filter Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open UniqueCFT.Entropy.Sweep
open Arm.Opening.Guard (Flat Column spot thin_of_germ germ)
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

/-- A flat strip of sufficiently small width has small conditional cost
against all flat or nonflat records at a fixed positive distance. -/
theorem axis {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ℕ} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν)
    (ha : Tendsto (fun i => (a i).val) l (𝓝 0)) {M d ε : ℝ}
    (hM : 0 ≤ M) (hd : 0 < d) (hε : 0 < ε) :
    ∃ b > (0:ℝ), ∀ᶠ i in l, ∀ (q : Fin 2) (J K P : Finset Site) (c : ℝ),
      Flat P →
      (∀ x ∈ P, |(a i).val*(x q.succ:ℝ)-c| ≤ b ∧ |(a i).val*(x (1-q).succ:ℝ)| ≤ M) →
      (∀ x ∈ P, ∀ y ∈ J ∪ K, d ≤ (a i).val*‖x-y‖) →
      Report.Layer.cmi ν J K P ≤ ε := by
  let R := M+1
  have hR : 0 < R := by dsimp only [R]; linarith only [hM]
  obtain ⟨w,hw,hW⟩ := thin_of_germ hν (germ hν) (d/R) ε (div_pos hd hR) hε
  let b := w*R/2
  have hb : 0 < b := by unfold b; positivity
  have hr := (Recovery.Plane.Seam.inverse_mesh ha).const_mul_atTop hR
  refine ⟨b,hb,?_⟩
  filter_upwards [hr.eventually hW,ha.eventually_le_const hb,ha.eventually_le_const zero_lt_one]
    with i hi hbi h₁i q J K P c hP hbox hsep
  have hdis : Disjoint P (J ∪ K) := Finset.disjoint_left.mpr fun x hx hy => by
    have h := hsep x hx x hy
    rw [sub_self,norm_zero,mul_zero] at h
    exact hd.not_ge h
  refine (Recovery.Plane.Seam.conditional_le_joint hν hdis).trans ?_
  let A := (a i).val
  have hA : 0 < A := (a i).property
  obtain ⟨u,hu,hshift⟩ := Arm.Opening.Guard.Shift.lattice_near (frame q)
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
  · rw [← Centered.translated_cmi hν u ∅ P (J ∪ K)]
    simpa only [show move u (∅ : Finset Site) = ∅ by simp [move]] using he
  · intro x hx y hy
    obtain ⟨x',rfl⟩ := (Equiv.addLeft u).surjective x
    obtain ⟨y',rfl⟩ := (Equiv.addLeft u).surjective y
    change d/R*(R*A⁻¹) ≤ ‖u+x'-(u+y')‖
    rw [add_sub_add_left_eq_sub,show d/R*(R*A⁻¹) = d/A by field_simp]
    exact (div_le_iff₀' hA).mpr (hsep x' ((mem_move u x').mp hx) y' ((mem_move u y').mp hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Slit
end
