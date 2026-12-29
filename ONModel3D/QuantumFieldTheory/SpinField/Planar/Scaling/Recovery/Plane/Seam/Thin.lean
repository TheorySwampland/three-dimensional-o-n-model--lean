module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Seam.Calculus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Faint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Slit.Shift.Vector

/-! Each horizontal strip is translated by an integer amount and read
in the same quarter-turn frame. The rounding error costs one site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Seam

open Critical Filter Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open UniqueCFT.Entropy.Sweep
open Scaling.Equator.Arm.Opening.Guard (Flat Column spot thin_of_germ germ)
open Stress.Fixed.Construction.Displacement
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ℕ} {a : ℕ → Spacing}

theorem inverse_mesh (ha : Tendsto (fun i => (a i).val) l (𝓝 0)) :
    Tendsto (fun i => ((a i).val)⁻¹) l atTop :=
  tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ha,.of_forall fun i => (a i).property⟩)

private def quarter : Circle × ℂ :=
  (⟨Complex.I,by
    change Complex.I ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,Complex.norm_I]⟩,0)

private theorem quarter_cell : quarter.2 ∈ UniqueCFT.Entropy.Sweep.cell := by
  rw [mem_cell]
  norm_num [quarter]

private theorem quarter_coordinate (x : Site) :
    (spot quarter x).re = -(x 2:ℝ) ∧ (spot quarter x).im = (x 1:ℝ) := by
  change (Complex.I * (embed ![x 1,x 2] + 0)).re = -(x 2:ℝ) ∧
    (Complex.I * (embed ![x 1,x 2] + 0)).im = (x 1:ℝ)
  simp [Complex.mul_re,Complex.mul_im,embed_re,embed_im]

theorem thin_cost (hν : IsFreeBoundaryState betaChi ν)
    (ha : Tendsto (fun i => (a i).val) l (𝓝 0))
    {M d ε : ℝ} (hM : 0 ≤ M) (hd : 0 < d) (hε : 0 < ε) :
    ∃ b > (0:ℝ), ∀ᶠ i in l, ∀ (J K P : Finset Site) (c : ℝ),
      Flat P →
      (∀ x ∈ P, |(a i).val*(x 2:ℝ)-c| ≤ b ∧ |(a i).val*(x 1:ℝ)| ≤ M) →
      (∀ x ∈ P, ∀ y ∈ J ∪ K, d ≤ (a i).val*‖x-y‖) →
      Report.Layer.cmi ν J K P ≤ ε := by
  let R := M+1
  have hR : 0 < R := by dsimp only [R]; linarith only [hM]
  obtain ⟨width,hwidth,hcol⟩ := thin_of_germ hν (germ hν) (d/R) ε (div_pos hd hR) hε
  let b := width*R/2
  have hb : 0 < b := by dsimp only [b]; positivity
  have ht := (inverse_mesh ha).const_mul_atTop hR
  refine ⟨b,hb,?_⟩
  filter_upwards [ht.eventually hcol,ha.eventually_le_const hb] with i hi hb'
    J K P c hP hbox hgap
  let A := (a i).val
  have hA : 0 < A := (a i).property
  have hdis : Disjoint P (J ∪ K) := Finset.disjoint_left.mpr fun x hx hy => by
    have h := hgap x hx x hy
    rw [sub_self,norm_zero,mul_zero] at h
    exact hd.not_ge h
  refine (conditional_le_joint hν hdis).trans ?_
  let z : Site := Pi.single 2 (-round (c/A))
  have hlat (x : Site) : (z+x) 2 = -(round (c/A)) + x 2 ∧ (z+x) 1 = x 1 := by
    simp [z]
  have hz : Flat (move z P) := by
    intro x hx
    obtain ⟨y,rfl⟩ := (Equiv.addLeft z).surjective x
    have hy : y ∈ P := (mem_move z y).mp hx
    simpa [z] using hP y hy
  have hfit : ∀ x ∈ move z P, spot quarter x ∈ Column width (R*A⁻¹) := by
    intro x hx
    obtain ⟨y,rfl⟩ := (Equiv.addLeft z).surjective x
    have hy : y ∈ P := (mem_move z y).mp hx
    obtain ⟨h₁,h₂⟩ := hbox y hy
    obtain ⟨hr,hm⟩ := quarter_coordinate (z+y)
    obtain ⟨hl₁,hl₂⟩ := hlat y
    change |(spot quarter (z+y)).re| ≤ width*(R*A⁻¹) ∧
      |(spot quarter (z+y)).im| ≤ 2*(R*A⁻¹)
    rw [hr,hm,hl₁,hl₂,abs_neg,Int.cast_add,Int.cast_neg]
    have hc := abs_sub_round (c/A)
    have hp : |(y 2:ℝ) - c/A| ≤ b/A := by
      apply (le_div_iff₀' hA).mpr
      calc
        _ = |A*((y 2:ℝ)-c/A)| := by rw [abs_mul,abs_of_pos hA]
        _ = |A*(y 2:ℝ)-c| := by congr 1; field_simp
        _ ≤ b := h₁
    constructor
    · rw [add_comm,← sub_eq_add_neg]
      refine (abs_sub_le _ (c/A) _).trans ((add_le_add hp hc).trans ?_)
      rw [← div_eq_mul_inv,← mul_div_assoc]
      apply (le_div_iff₀ hA).mpr
      rw [add_mul,div_mul_cancel₀ _ hA.ne']
      have hh : A ≤ b := hb'
      dsimp only [b] at hh ⊢
      nlinarith only [hh,mul_pos hwidth hR]
    · rw [← div_eq_mul_inv,← mul_div_assoc]
      apply (le_div_iff₀' hA).mpr
      calc
        _ = |A*(y 1:ℝ)| := by rw [abs_mul,abs_of_pos hA]
        _ ≤ M := h₂
        _ ≤ _ := by dsimp only [R]; linarith only [hM]
  have he := hi quarter quarter_cell (move z P) (move z (J ∪ K)) hz hfit ?_
  · rw [← Centered.translated_cmi hν z ∅ P (J ∪ K)]
    simpa only [show move z (∅ : Finset Site) = ∅ by simp [move]] using he
  · intro x hx y hy
    obtain ⟨u,rfl⟩ := (Equiv.addLeft z).surjective x
    obtain ⟨v,rfl⟩ := (Equiv.addLeft z).surjective y
    have hu : u ∈ P := (mem_move z u).mp hx
    have hv : v ∈ J ∪ K := (mem_move z v).mp hy
    change d/R*(R*A⁻¹) ≤ ‖z+u-(z+v)‖
    rw [add_sub_add_left_eq_sub,show d/R*(R*A⁻¹) = d/A by field_simp]
    exact (div_le_iff₀' hA).mpr (hgap u hu v hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Seam
end
