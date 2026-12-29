module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Combination
import Mathlib.Tactic.Positivity

/-! The common factorial estimate on the weighted entries implies
the scalar growth condition for the entire Banach dual. The extension
from bounded to arbitrary tables is only used algebraically. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension

open Module BoundedContinuousFunction Selection.Terminal

variable {Ω α ι : Type} {T : Observation ι α} {z : Ω → α} {c : Ω → ℝ}

def Bounded (T : Observation ι α) (z : Ω → α) (c : Ω → ℝ) : Prop :=
  ∀ v : List ι, ∃ C > (0:ℝ), ∀ w : List ι, ∀ ω,
    ‖(c ω:ℂ) * T.seed (move T z (v ++ w) ω)‖ ≤ C^(w.length+1) * w.length.factorial

variable [TopologicalSpace Ω] [DiscreteTopology Ω]

abbrev Functional (Ω : Type) [TopologicalSpace Ω] := (Ω →ᵇ ℂ) →L[ℂ] ℂ

def ReadsBounded (c : Ω → ℝ) (R : (Ω → ℂ) →ₗ[ℂ] (Ω →ᵇ ℂ)) : Prop :=
  ∀ f : Ω → ℂ, ∀ B ≥ (0:ℝ), (∀ ω, ‖(c ω:ℂ) * f ω‖ ≤ B) →
    ‖R f‖ ≤ B ∧ ∀ ω, R f ω = (c ω:ℂ) * f ω

theorem retraction (c : Ω → ℝ) :
    ∃ R : (Ω → ℂ) →ₗ[ℂ] (Ω →ᵇ ℂ), ReadsBounded c R := by
  let j : (Ω →ᵇ ℂ) →ₗ[ℂ] (Ω → ℂ) :=
    { toFun := fun f => f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨L,hL⟩ := j.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr fun _ _ h => BoundedContinuousFunction.ext (congrFun h))
  let D : (Ω → ℂ) →ₗ[ℂ] (Ω → ℂ) :=
    { toFun := fun f ω => (c ω:ℂ) * f ω
      map_add' := fun f g => funext fun ω => mul_add (c ω:ℂ) (f ω) (g ω)
      map_smul' := fun a f => funext fun ω => mul_left_comm (c ω:ℂ) a (f ω) }
  refine ⟨L.comp D,fun f B hB hf => ?_⟩
  let g : Ω →ᵇ ℂ := ofNormedAddCommGroupDiscrete (D f) B hf
  have he : (L.comp D) f = g := DFunLike.congr_fun hL g
  rw [he]
  exact ⟨(BoundedContinuousFunction.norm_le hB).mpr hf,fun _ => rfl⟩

variable {R : (Ω → ℂ) →ₗ[ℂ] (Ω →ᵇ ℂ)}

def integrate (R : (Ω → ℂ) →ₗ[ℂ] (Ω →ᵇ ℂ)) (x : Functional Ω) :
    Dual ℂ (Ω → ℂ) := x.toLinearMap.comp R

omit [DiscreteTopology Ω] in
theorem integrate_continuous (R : (Ω → ℂ) →ₗ[ℂ] (Ω →ᵇ ℂ)) (f : Ω → ℂ) :
    ∃ A : Functional Ω →L[ℝ] ℂ, ∀ x, A x = integrate R x f :=
  ⟨(ContinuousLinearMap.apply ℂ ℂ (R f)).restrictScalars ℝ,fun _ => rfl⟩

omit [DiscreteTopology Ω] in
theorem combine_move (R : (Ω → ℂ) →ₗ[ℂ] (Ω →ᵇ ℂ)) (x : Functional Ω)
    (v w : List ι) :
    w.foldl (combine T z (integrate R)).shift (x,v) = (x,v ++ w) := by
  induction w generalizing v with
  | nil => simp
  | cons i w ih =>
    simp only [List.foldl_cons]
    change w.foldl _ (x,v ++ [i]) = _
    rw [ih,List.append_assoc]
    rfl

omit [DiscreteTopology Ω] in
theorem Bounded.growth (h : Bounded T z c) (hr : ReadsBounded c R) :
    Branch.Growth (combine T z (integrate R)) := by
  rintro ⟨x,v⟩
  obtain ⟨C,hC,hb⟩ := h v
  refine ⟨(‖x‖+1)*C,by positivity,fun w => ?_⟩
  rw [combine_move]
  let f := fun ω => T.seed (move T z (v ++ w) ω)
  have hu := (hr f (C^(w.length+1) * w.length.factorial) (by positivity) (hb w)).1
  have hx : ‖x‖ ≤ (‖x‖+1)^(w.length+1) :=
    (le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_left (norm_nonneg x)) (Nat.succ_ne_zero _))
  rw [mul_pow,mul_assoc]
  exact (x.le_opNorm (R f)).trans (mul_le_mul hx hu (norm_nonneg _) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension
end
