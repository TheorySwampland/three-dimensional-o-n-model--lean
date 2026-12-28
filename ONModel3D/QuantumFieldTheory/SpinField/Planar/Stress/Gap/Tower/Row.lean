module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Schedule

/-! # Physical rows for a shrinking insertion -/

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

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

variable {C B R : ℝ} {j r : ℕ}

structure Row (ν : ProbabilityMeasure (SpinConfiguration 2)) (p B R : ℝ)
    (n : ℕ) (X : Observable) (r : ℕ) : Prop where
  scalar : IsScalarProbe X
  support : DependsOn X (box r : Set Site)
  initial : prediction X r ≤ B * ((mesh n).val * r) ^ (-p)
  mirror : ∀ k : ℕ, 2 * r ≤ k → (mesh n).val * k ≤ R →
    Shell.mirror ν X k ≤ B * ((mesh n).val * k) ^ (-p)

theorem Row.wall (h : Row ν p B R j X r) (hB : 0 < B) (hC : 0 < C) (hr : 0 < r)
    (ht : TransferAt ν (max 0 p) C r) {L : ℕ} (hL : 2*r ≤ L) (hL' : (mesh j).val * L ≤ R) :
    prediction X L ≤ (C * (B+B)) * ((mesh j).val * L) ^ (-p) := by
  have hs : r ≤ L := by omega
  have hp := (mesh j).property
  refine ht.bound hC hB (le_max_right ..) hr hL h.scalar.bounded h.support ?_ ?_
  · exact weighted_le (le_max_right ..) hB.le (mul_pos hp (Nat.cast_pos.mpr hr))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) hp.le) h.initial
  · exact fun k hk hk' => h.mirror k hk ((mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hk') hp.le).trans hL')

theorem degree_of_rows (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hB : 0 < B) (hR : 0 < R)
    (hr : Tendsto V.r atTop atTop)
    (h : ∀ᶠ j in atTop, Row ν p B R (n j) (V.X j) (V.r j)) : V.Degree p := by
  obtain ⟨C, hC, hc⟩ := exists_transfer hν ht (le_max_left 0 p)
  let D := C * (B+B)
  refine ⟨D + 1, by unfold D; positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hR] with u hu
  have hL := PointSource.fraction_limit hn hu.1
  have h₁ := (hL.rpow_const (p := -p) (Or.inl hu.1.ne')).const_mul D
  have hl := (V.support_vanishes hn).const_mul 2
  rw [mul_zero] at hl
  filter_upwards [h, hr.eventually hc, hr.eventually_gt_atTop 0, hL.eventually_le_const hu.2,
    hl.eventually_lt hL hu.1, h₁.eventually_le_const
      (mul_lt_mul_of_pos_right (lt_add_one D) (Real.rpow_pos_of_pos hu.1 (-p)))]
    with j hj ht' hr' h₃ h₄ h₅
  refine (hj.wall hB hC hr' ht' (L := ⌊u * n j⌋₊) ?_ h₃).trans h₅
  apply (Nat.cast_le (α := ℝ)).mp
  apply (mul_le_mul_iff_right₀ (mesh (n j)).property).mp
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_left_comm]
  exact h₄.le

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
