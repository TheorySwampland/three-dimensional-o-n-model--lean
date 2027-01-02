module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Prepare.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Interior.Normal
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith

/-! Projection onto the closure of bounded local vacuum vectors gives a single normal that tests all scalar phases. This avoids any measurable choice of local approximants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Prepare

open Real (exp)
open Set
open scoped InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B N : VonNeumannAlgebra H} {Ω x y z : H} {X Y : H →L[ℂ] H}
    {A C R R' ε ε' k K t : ℝ}

attribute [local instance] InnerProductSpace.complexToReal
variable {v p : H}

def reached (B : VonNeumannAlgebra H) (Ω : H) (R : ℝ) : Set H :=
  {x | ∃ Y ∈ B, ‖Y‖ ≤ R ∧ Y Ω = x}

theorem zero (hR : 0 ≤ R) : (0:H) ∈ reached B Ω R :=
  ⟨0,zero_mem _,by simpa using hR,rfl⟩

theorem convex (B : VonNeumannAlgebra H) (Ω : H) (R : ℝ) :
    Convex ℝ (reached B Ω R) := by
  rintro _ ⟨X,hX,h₁,rfl⟩ _ ⟨Y,hY,h₂,rfl⟩ a b ha hb he
  refine ⟨(a:ℂ) • X + (b:ℂ) • Y,
    add_mem (B.toStarSubalgebra.smul_mem hX _) (B.toStarSubalgebra.smul_mem hY _),?_,?_⟩
  · refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    refine (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)).trans ?_
    rw [← add_mul,he,one_mul]
  rw [_root_.add_apply,_root_.smul_apply,_root_.smul_apply,
    Complex.coe_smul,Complex.coe_smul]

theorem project (B : VonNeumannAlgebra H) (Ω y : H) (hR : 0 ≤ R) :
    ∃ p ∈ closure (reached B Ω R), 0 ≤ ⟪y-p,p⟫_ℝ ∧
      ∀ x ∈ reached B Ω R, ⟪y-p,x⟫_ℝ ≤ ⟪y-p,p⟫_ℝ := by
  have hc := (convex B Ω R).closure
  obtain ⟨p,hp,he⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨0,subset_closure (zero hR)⟩ isClosed_closure.isComplete hc y
  have hh := (norm_eq_iInf_iff_real_inner_le_zero hc hp).mp he
  have h₀ := hh 0 (subset_closure (zero hR))
  rw [inner_sub_right,inner_zero_right] at h₀
  refine ⟨p,hp,sub_nonpos.mp h₀,fun x hx => ?_⟩
  have hi := hh x (subset_closure hx)
  rwa [inner_sub_right,sub_nonpos] at hi

theorem support (hh : ∀ w ∈ reached B Ω R, ⟪v,w⟫_ℝ ≤ ⟪v,p⟫_ℝ)
    (hx : Admits B Ω x R ε) :
    ‖⟪v,x⟫_ℂ‖ ≤ ⟪v,p⟫_ℝ + ‖v‖*ε := by
  obtain ⟨a,ha,he⟩ := Interior.phase zero_le_one ⟪v,x⟫_ℂ
  obtain ⟨X,hX,h₁,e₁⟩ := hx
  let Y := a • X
  have hy : Y Ω ∈ reached B Ω R := by
    refine ⟨Y,B.toStarSubalgebra.smul_mem hX _,?_,rfl⟩
    rw [show Y = a • X from rfl,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans h₁
  have h₂ : ‖a • x-Y Ω‖ ≤ ε := by
    rw [show Y = a • X from rfl,_root_.smul_apply,← smul_sub,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans e₁
  have h₃ := (real_inner_le_norm v (a • x-Y Ω)).trans
    (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
  rw [inner_sub_right] at h₃
  have h₄ : ⟪v,a • x⟫_ℝ = ‖⟪v,x⟫_ℂ‖ := by
    change (⟪v,a • x⟫_ℂ).re = _
    rw [inner_smul_right,he,one_mul]
  linarith only [hh _ hy,h₃,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Prepare
end
