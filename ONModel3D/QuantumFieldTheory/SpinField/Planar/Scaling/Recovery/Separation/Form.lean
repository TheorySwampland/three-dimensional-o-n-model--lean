module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cluster.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary.Row
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! # Uniform energy of bounded windows along a weakly convergent mesh -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation

open MeasureTheory Filter
open Critical Scaling NonGaussian QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}

open Current.Lattice.Layer (Loaded mesh mesh_pos)
open Smooth (board board_card)
open Block.Smooth (fine factor on_board)
open Block.Union.Boundary (row_bound)

theorem unit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop, mesh z (a i) ≤ A * Critical.amplitude ν (meshRadius (a i)) := by
  obtain ⟨w,A,_,hA,_,he,hw⟩ := Cluster.extension hν hS ha h hμ
  refine ⟨A,hA,?_⟩
  filter_upwards [he,(Ratio.tendsto_atBot_of_vanishing ha).eventually hw] with i hi h₀
  have ht := h₀.1
  rw [hi] at ht
  exact ht

theorem supported_form (hν : IsFreeBoundaryState betaChi ν) {w : Site → ℝ}
    {V : Finset Site} (hv : ∀ x, w x ≠ 0 → x ∈ V) (Y : Finset Site) :
    spinForm ν Y (fun x => |w x|) ≤ spinForm ν V (fun x => |w x|) := by
  have h {u : Site → ℝ} (hu : ∀ x, 0 ≤ u x) (hz : ∀ x, w x = 0 → u x = 0) :
      ∑ x ∈ Y, u x ≤ ∑ x ∈ V, u x := by
    rw [← Finset.sum_filter_of_ne (p := fun x => w x ≠ 0)
      (fun x _ hx h₀ => hx (hz x h₀))]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => hv x (Finset.mem_filter.mp hx).2) (fun x _ _ => hu x)
  have hp (x y : Site) : 0 ≤ |w x| * |w y| * twoPoint ν (y-x) :=
    mul_nonneg (by positivity) (Threshold.twoPoint_nonneg hν _)
  unfold spinForm
  refine le_trans (h (fun x => Finset.sum_nonneg fun y _ => hp x y)
    (fun x hx => by simp [hx])) ?_
  exact Finset.sum_le_sum fun x _ => h (hp x) fun y hy => by simp [hy]

theorem form_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {B : ℝ} (hB : 0 < B) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ (Y : Finset Site) (w : Site → ℝ),
      Loaded z (a i) B R w → spinForm ν Y (fun x => |w x|) ≤ C := by
  obtain ⟨A,hA,h₀⟩ := unit hν hS ha h hμ
  obtain ⟨k,hk⟩ := exists_nat_ge R
  have hK := slidingConstant_pos
  have hF := Block.Smooth.factor_pos k
  refine ⟨144 * slidingConstant * 2197 * (B * (A * factor k))^2,by positivity,?_⟩
  filter_upwards [h₀] with i hi Y w hw
  let b := fine k (a i)
  let r := meshRadius b
  have hv (x : Site) (hx : w x ≠ 0) : x ∈ board b := by
    apply on_board (a := a i)
    rw [show ‖location (a i) x‖ = _ from norm_sample_site (a i) x]
    exact (hw.support x hx).trans (hk.trans (le_add_of_nonneg_right zero_le_one))
  have hu := hi.trans (mul_le_mul_of_nonneg_left (Block.Smooth.amplitude hν k (a i)) hA.le)
  have hs : ∑ x ∈ board b, |w x|^2 ≤
      2197 * (r:ℝ)^3 * (B * (A * (factor k * Critical.amplitude ν r)))^2 := by
    refine (Finset.sum_le_sum (s := board b) (fun x _ =>
      pow_le_pow_left₀ (abs_nonneg _) ((hw.bound x).trans (mul_le_mul_of_nonneg_left hu hB.le)) 2)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (board_card b) (sq_nonneg _)
  have ht : Critical.amplitude ν r ^ 2 * ((r:ℝ)^3 * boxSum ν r) = 1 :=
    amplitude_sq_mul (Mesh.input_of_free hν).positive.twoPoint_nonneg (meshRadius_pos b)
  have hp := Threshold.boxSum_pos hν r
  refine (supported_form hν hv Y).trans ((row_bound hν b _).trans ?_)
  refine (mul_le_mul_of_nonneg_left hs (mul_nonneg (by positivity) hp.le)).trans_eq ?_
  conv_rhs => rw [← mul_one (144 * _ * _ * _),← ht]
  unfold r
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation
end
