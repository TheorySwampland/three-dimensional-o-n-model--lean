module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Integral

/-! # A gain beyond the first power suffices for infinity -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Visitor

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {m : ℕ} {Δ B t p : ℝ} {A : Tensor} {l : Fin m → Fin 2}
    {x : Point 2} {y : Config 2 m}
variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

/-- Cost of the odd component before removing the mesh and the positive width. -/
def Decay (ν : ProbabilityMeasure (SpinConfiguration 2)) (Z : Local c n)
    (z : Spacing → Spacing) (Δ B : ℝ) (l : Fin m → Fin 2) (y : Config 2 m) : Prop :=
  ∀ a : Fin 3, ∃ C q : ℝ, 1 < q ∧
    ∀ᶠ r in atTop, ∀ u ∈ unitShell, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop,
      |reader ν Z z Δ B l y a r u t j| ≤ C * r ^ (-q) * r ^ (-(3:ℝ))

theorem wave_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G)
    (hy : Function.Injective (withCenter y))
    (hb : Decay ν Z z Δ B l y) (a : Fin 3) :
    Tendsto (fun r : ℝ => r^4 * ∫ u in unitShell, wave G c Δ B l y a r u)
      atTop (𝓝 0) := by
  obtain ⟨C,q,hq,hh⟩ := hb a
  have ht' := (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).const_mul (C * volume.real unitShell)
  rw [mul_zero] at ht'
  have hR := regular hν hS h ht hn hd hG B
  apply squeeze_zero_norm' _ ht'
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_far hy,hh] with r hr hr' hh'
  have hi := average_bound (wave_continuous hR l a hr')
    (fun u hu => reader_bound hν hS h ht hn hd hG B l a hr' hu (hh' u hu))
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hr 4)]
  refine (mul_le_mul_of_nonneg_left hi (pow_pos hr 4).le).trans_eq ?_
  rw [show -(q-1) = 4 + -q + -(3:ℝ) by ring, Real.rpow_add hr, Real.rpow_add hr,
    Real.rpow_ofNat]
  ring

theorem of_decay (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G)
    (b : Point 2) (hy : Function.Injective (withCenter y)) (hb : Decay ν Z z Δ B l y) :
    Tendsto (fun r : ℝ => r^4 * ∫ u in unitShell,
      Compact.active G c Δ B (strain (field b) u) l (r • u) y) atTop (𝓝 0) := by
  have hh := tendsto_finsetSum Finset.univ fun a (_ : a ∈ Finset.univ) =>
    (wave_limit hν hS h ht hn hd hG hy hb a).const_mul (b a)
  simp only [mul_zero,Finset.sum_const_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_far hy] with r hr
  rw [field_wave (regular hν hS h ht hn hd hG B) b l hr,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_left_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity
end
