module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Auxiliary
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Column.Average
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Subset

/-! The three point reading at a site with one leg in a window around it. In a damaged state it is compared with the window sums, and in the free state the sum over the window has the unit of one short mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Threshold Relative Relative.Weak NearLeg Encounter
open Charge.Tail (radius radius_sub)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ}

/-- The same sign triangle summed over a window around the site. -/
theorem near_visit (J : State) (x u v : Site) (Q : Finset Site) {A W : ℝ} (hA : J.pair x v ≤ A)
    (hW : ∑ z ∈ Q, J.visit x v z ≤ W) :
    (∑ z ∈ Q, J.pair x z) * J.visit x u v ≤ A * ∑ z ∈ Q, J.visit x u z + W * J.pair x u := by
  have h := Finset.sum_le_sum (s := Q) fun z _ => triangle J x u v z
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul] at h
  have hv : 0 ≤ ∑ z ∈ Q, J.visit x u z := Finset.sum_nonneg fun _ _ => J.nonneg _
  have h₁ := mul_le_mul_of_nonneg_left hA hv
  have h₂ := mul_le_mul_of_nonneg_right hW (show 0 ≤ J.pair x u from J.nonneg _)
  linarith only [h,h₁,h₂]

/-- The sum over a window for an arbitrary far leg, with the density at the distance of this leg. -/
theorem local_row_far (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : ℕ) (x v : Site), (2:ℝ)^i ≤ ‖v-x‖ →
      ∑ z ∈ (box (2*2^i)).image (x + ·), Bridge.fourPoint ν x x v z ≤
        C * width ν ρ i * ((2:ℝ)^i)^3 * boxDensity ν (radius (v-x)) := by
  obtain ⟨Z,hZ,hc⟩ := column hν hρ hρ' 3
  refine ⟨Z*512,by positivity,fun i x v hv => ?_⟩
  let o : Site := fun j => x j - ((4*2^i:ℕ):ℤ)
  have hside : 2^(i+3) = 8*2^i := by ring
  have hx : x ∈ block o (i+3) := by
    rw [block,mem_cube,hside]
    intro j
    have : 0 < 2^i := by positivity
    simp only [o]
    push_cast
    constructor <;> linarith only [show (0:ℤ) < 2^i by positivity]
  have hsub : (box (2*2^i)).image (x + ·) ⊆ block o (i+3) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    rw [block,mem_cube,hside]
    intro j
    have hj := (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mp hy j
    simp only [o,Pi.add_apply]
    push_cast at hj ⊢
    constructor <;> linarith only [hj.1,hj.2,show (0:ℤ) < 2^i by positivity]
  have h := (hc (J := lattice hν) (o := o) (i := i+3) (x := x) (t := v) hx
    (by rw [Nat.add_sub_cancel,dist_eq_norm]; exact hv) (lattice_pair hν x v).le
    fun z _ => (lattice_visit hν x v z).le).2
  have hb : 0 ≤ boxDensity ν (radius (v-x)) := div_nonneg (boxSum_pos hν _).le (by positivity)
  have hd : duration ν ρ (i+3) ≤ 512 * (((2:ℝ)^i)^3 * width ν ρ i) := by
    rw [duration,pow_add]
    have := width_anti hν hρ (Nat.le_add_right i 3)
    calc _ = 512 * (((2:ℝ)^i)^3 * width ν ρ (i+3)) := by ring
      _ ≤ _ := by gcongr
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => ?_).trans ?_
  · rw [← lattice_visit hν]
    exact (lattice hν).nonneg _
  simp only [lattice_visit] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hd (mul_nonneg hZ.le hb)).trans_eq (by ring))

/-- The sum over a window whose far leg lies on the scale of the window. -/
theorem local_row (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : ℕ) (x v : Site), (2:ℝ)^i ≤ ‖v-x‖ → ‖v-x‖ ≤ 2*(2:ℝ)^i →
      ∑ z ∈ (box (2*2^i)).image (x + ·), Bridge.fourPoint ν x x v z ≤
        C * width ν ρ i * ((2:ℝ)^i)^3 * boxDensity ν (2^i) := by
  obtain ⟨C,hC,h⟩ := local_row_far hν hρ hρ'
  have hf := factor_pos
  refine ⟨C*factor,by positivity,fun i x v hv hv' => (h i x v hv).trans ?_⟩
  have hw := width_pos hν ρ i
  have hd := density_near hν (D := 2^i) (b := v-x) (by positivity)
    (by push_cast; linarith only [hv,norm_nonneg (v-x)])
    (by push_cast; linarith only [hv',show 0 < (2:ℝ)^i by positivity])
  calc _ ≤ C * width ν ρ i * ((2:ℝ)^i)^3 * (factor * boxDensity ν (2^i)) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
