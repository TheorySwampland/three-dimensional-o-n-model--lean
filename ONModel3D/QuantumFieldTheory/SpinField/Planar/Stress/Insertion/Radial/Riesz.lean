module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Band
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! A bound against arbitrary exterior magnetic words gives a vector on
each sphere. The normalization of its scalar product records the physical
magnetic insertions rather than their inverted positions. -/

variable {G F : ScalarStressKernel 2 (Fin 2)} {Δ p t ρ C : ℝ} {c : Fixed.Part}

def Represents (G F : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (c : Fixed.Part) (ρ : ℝ)
    (v : Space G Δ) : Prop :=
  ∀ a : Word, ⟪v,radialVector G Δ ρ a⟫_ℝ = Fixed.Gap.target F c a.label (ρ • a.outer)

def reading (F : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (c : Fixed.Part) (ρ : ℝ)
    (x : Word) : ℝ :=
  Fixed.Gap.target F c x.label (ρ • x.outer) / (ρ ^ (-(x.length:ℝ)*Δ) * x.scale Δ)

theorem radial_factor_pos (Δ : ℝ) (hρ : 0 < ρ) (x : Word) :
    0 < ρ ^ (-(x.length:ℝ)*Δ) * x.scale Δ :=
  mul_pos (Real.rpow_pos_of_pos hρ _) (x.scale_pos _)

theorem represents_iff (hρ : 0 < ρ) (v : Space G Δ) :
    Represents G F Δ c ρ v ↔ ∀ a, ⟪v,vector G Δ a⟫_ℝ = reading F Δ c ρ a := by
  unfold Represents reading radialVector
  refine forall_congr' fun a => ?_
  rw [real_inner_smul_right,eq_div_iff (radial_factor_pos Δ hρ a).ne',mul_comm]

theorem Represents.unique {u v : Space G Δ} (hu : Represents G F Δ c ρ u)
    (hv : Represents G F Δ c ρ v) (hρ : 0 < ρ) : u = v :=
  inner_vector_ext fun x =>
    ((represents_iff hρ u).mp hu x).trans ((represents_iff hρ v).mp hv x).symm

theorem riesz_word {A : Word → ℝ} (hC : 0 ≤ C)
    (h : ∀ p : Raw, ‖lin A p‖ ≤ C * ‖lift G Δ p‖) :
    ∃ v : Space G Δ, ‖v‖ ≤ C ∧ ∀ a, ⟪v,vector G Δ a⟫_ℝ = A a := by
  let φ := (lin A).extendOfNorm (lift G Δ)
  let v := (InnerProductSpace.toDual ℝ (Space G Δ)).symm φ
  have he (x : Space G Δ) : ⟪v,x⟫_ℝ = φ x := InnerProductSpace.toDual_symm_apply
  refine ⟨v,?_,fun a => ?_⟩
  · have hb : ‖φ v‖ ≤ C * ‖v‖ :=
      LinearMap.norm_extendOfNorm_apply_le (dense_lift G Δ) C h v
    rw [← he,real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),sq] at hb
    rcases (norm_nonneg v).eq_or_lt with h' | h'

    · exact h'.symm.trans_le hC
    exact le_of_mul_le_mul_right hb h'
  rw [he,← lift_raw]
  exact (LinearMap.extendOfNorm_eq (dense_lift G Δ) ⟨C,h⟩ (raw a)).trans (lin_raw _ _)

theorem read_bound (hρ : 0 < ρ)
    (h : ∀ {ι : Type} [Fintype ι] (a : ι → Word) (w : ι → ℝ),
      |∑ j, w j * Fixed.Gap.target F c (a j).label (ρ • (a j).outer)| ≤
        C * ‖∑ j, w j • radialVector G Δ ρ (a j)‖) (p : Raw) :
    ‖lin (reading F Δ c ρ) p‖ ≤ C * ‖lift G Δ p‖ := by
  let b (a : Word) := ρ ^ (-(a.length:ℝ)*Δ) * a.scale Δ
  have hv (a : Word) : (p a / b a) • radialVector G Δ ρ a = p a • vector G Δ a := by
    rw [radialVector,smul_smul,show p a / b a * _ = p a from
      div_mul_cancel₀ _ (radial_factor_pos Δ hρ a).ne']
  have hr (a : Word) : p a • reading F Δ c ρ a =
      (p a / b a) * Fixed.Gap.target F c a.label (ρ • a.outer) := by
    rw [reading,smul_eq_mul]
    unfold b
    ring
  rw [← lin_vector,lin_combine,lin_combine,Real.norm_eq_abs]
  simp only [combine, hr]
  have he := h (fun a : p.support => a.val) (fun a => p a.val / b a.val)
  simp only [hv] at he
  exact he

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
