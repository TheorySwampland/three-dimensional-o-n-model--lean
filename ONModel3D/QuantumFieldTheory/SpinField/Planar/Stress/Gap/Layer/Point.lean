module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Power

/-!
# The null space of separated sources

A null source has small free prediction at every fixed physical
radius. The criterion is independent of any representation of the
rotation group.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace PointSource

variable {V : PointSource n} {φ : ℕ → ℕ}

def Null (V : PointSource n) : Prop :=
  ∀ u : ℝ, 0 < u → Tendsto (fun j => prediction (V.X j) ⌊u * n j⌋₊) atTop (𝓝 0)

theorem Degree.mono (h : V.Degree p) {p' : ℝ} (hp : p ≤ p') : V.Degree p' := by
  obtain ⟨C, hC, hh⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hh, Ioo_mem_nhdsGT zero_lt_one] with u he hu
  filter_upwards [he] with j hj
  exact hj.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2.le (neg_le_neg hp)) hC.le)

theorem Degree.along (hd : V.Degree p) (hφ : Tendsto φ atTop atTop) :
    (V.along hφ).Degree p := by
  obtain ⟨C, r, hC, hr, hp⟩ := hd.power
  exact (hp.along hφ).degree hC hr

theorem Invisible.along (hi : V.Invisible ν Q) (hφ : Tendsto φ atTop atTop) :
    (V.along hφ).Invisible ν Q :=
  fun m d hd => hφ.eventually (hi m d hd)

theorem Null.along (h : V.Null) (hφ : Tendsto φ atTop atTop) :
    (V.along hφ).Null :=
  fun u hu => (h u hu).comp hφ

theorem Null.degree (h : V.Null) (p : ℝ) : V.Degree p := by
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (h u hu).eventually_le_const (mul_pos zero_lt_one (Real.rpow_pos_of_pos hu _))

theorem Invisible.null_of_le (hi : V.Invisible ν Q) (hn : Tendsto n atTop atTop)
    (hd : V.Degree p) (hp : p ≤ 2) (hv : LowerVacuum ν Q) (h4 : Fourth ν a) (ha : 2 < a) :
    V.Null :=
  fun _ hu => h4.prediction_zero (lt_trans (by norm_num) ha) ha hn (hd.mono hp)
    (hv n hn V (hd.mono hp) hi) hu

def zero (n : ℕ → ℕ) : PointSource n where
  X _ := 0
  r _ := 0
  bounded _ := .of_continuous continuous_const
  support _ := fun _ _ _ => rfl
  shrinks _ := .of_forall fun _ => by simp

theorem zero_null (n : ℕ → ℕ) : (zero n).Null := by
  intro u _
  refine tendsto_const_nhds.congr fun j => ?_
  have h := prediction_smul (0 : ℝ) (0 : Observable) ⌊u * n j⌋₊
  simpa only [zero, zero_smul, abs_zero, zero_mul] using h.symm

theorem zero_invisible (n : ℕ → ℕ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (Q : Tests) :
    (zero n).Invisible ν Q := by
  intro m d hd
  refine .of_forall fun j b hb k hk hk' F hF => ?_
  simp [zero, pairing, hd.le]

end PointSource

theorem Gradient.of_zero (h : Tendsto
    (fun k => mixed ν (Z.X k) (Z.X k) 0 (twice ⌊u * n k⌋₊)) atTop (𝓝 0)) :
    Gradient ν Q Z u := by
  refine ⟨fun _ => PointSource.zero n, fun _ _ _ => 0,
    fun _ => ⟨(PointSource.zero_null n).degree _, PointSource.zero_invisible n ν Q⟩, ?_, ?_⟩
  · intro i j
    refine .of_forall fun t => ?_
    simp only [PointSource.zero, mixed, Pi.zero_apply, zero_mul, integral_zero]
    exact tendsto_const_nhds
  · simpa only [deriv_const, mul_zero, Finset.sum_const_zero] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
