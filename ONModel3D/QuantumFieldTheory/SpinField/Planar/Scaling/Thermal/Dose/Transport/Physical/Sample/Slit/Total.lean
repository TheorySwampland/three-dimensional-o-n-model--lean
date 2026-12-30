module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright.Span
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright.Total
import UniqueCFT.Entropy.WordVector

/-! Positive contractions in the disk span the entire real space
on the vacuum. Their two-sided graph approximation in particular
approximates the first leg. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy.PulseWord.Algebra
open Quarter Filter
open scoped Topology InnerProductSpace Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M R : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {N : Set ℂ → VonNeumannAlgebra H} {X Y : Set ℂ}

theorem Generates.total (h : Generates M P) (B : Board N R P X Y) (k : StandardAt M Ω)
    {b : H} (hb : ∀ A ∈ M, (∀ x ∈ P, A x ∈ P) → ⟪b,A Ω⟫_ℂ = 0) : b = 0 := by
  have hz (A : H →L[ℂ] H) (ha : A ∈ Submodule.span ℂ (positiveMaps M P : Set (H →L[ℂ] H))) :
      ⟪b,A Ω⟫_ℂ = 0 := by
    induction ha using Submodule.span_induction with
    | mem T hT => exact hb T hT.1 hT.2
    | zero => rw [zero_apply,inner_zero_right]
    | add A B _ _ ia ib => rw [add_apply,inner_add_right,ia,ib,add_zero]
    | smul c T _ ih => rw [smul_apply,inner_smul_right,ih,mul_zero]
  refine ext_inner_right ℂ fun y => ?_
  rw [inner_zero_left]
  refine DenseRange.induction_on k.1 y (isClosed_eq (continuous_const.inner continuous_id)
    continuous_const) fun A => ?_
  change ⟪b,A.val Ω⟫_ℂ = 0
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp (h.approx B A.property Ω)
  choose T hT he using hf
  have h₁ : Tendsto (fun n => T n Ω) atTop (𝓝 (A.val Ω)) :=
    ht.fst_nhds.congr fun n => congrArg Prod.fst (he n)
  exact tendsto_nhds_unique (((innerSL ℂ b).continuous.tendsto _).comp h₁)
    (tendsto_const_nhds.congr fun i => (hz _ (hT i)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion)
open Selection.Threshold (Fiber level)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : UniqueCFT.Geometry.Wedge.Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}

open UniqueCFT.Modular (standard)
open UniqueCFT.Modular.Inclusion (StandardAt)
open Quarter

variable (h : Heated M D P C K m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "V" => value h I hI

theorem Bright.Generates.vacuum_span {A : VonNeumannAlgebra H} (hg : Bright.Generates A P)
    (k : StandardAt A Ω) (S : Set (F).E)
    (hs : ∀ T ∈ A, ‖T‖ ≤ 1 → (∀ x ∈ P, T x ∈ P) →
      ∃ z ∈ S, V z = T Ω) (x : (F).E) :
    x ∈ (Submodule.span ℝ S).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun b hb => ?_
  obtain ⟨_,_,⟨B⟩⟩ := h.board
  have hz : V b = 0 := by
    refine hg.total B k fun T ht hp => ?_
    let c := (‖T‖ + 1)⁻¹
    have hc : 0 < c := inv_pos.mpr (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos)
    have ht' : (c:ℂ) • T ∈ A := A.toStarSubalgebra.smul_mem ht _
    have hn : ‖(c:ℂ) • T‖ ≤ 1 := by
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hc.le]
      exact inv_mul_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) (add_nonneg (norm_nonneg _) zero_le_one)
    obtain ⟨z,hsz,he⟩ := hs _ ht' hn (fun y hy => h.cone_scale hc.le (hp y hy))
    have hi : ⟪V b,V z⟫_ℂ = 0 := by
      refine Complex.ext ?_ (inner_fixed (value_real h I hI b) (value_real h I hI z))
      rw [← value_inner]
      exact (Submodule.mem_orthogonal' _ _).mp hb _ (Submodule.subset_span hsz)
    rw [he,smul_apply,inner_smul_right] at hi
    exact (mul_eq_zero.mp hi).resolve_left (Complex.ofReal_ne_zero.mpr hc.ne')
  rw [value_inner,hz,inner_zero_left,Complex.zero_re]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
