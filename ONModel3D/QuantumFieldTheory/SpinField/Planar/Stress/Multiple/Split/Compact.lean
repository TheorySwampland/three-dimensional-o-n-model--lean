module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Split.Spacing

/-!
# A common separating radius for compact configurations
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Fixed.Shell.Visitor (labels points)
open Insertion.Radial (Index color dir coefficient)

variable {k m n : ℕ} {K : Kernel 2} {Δ B t : ℝ}

open Stress.Geometry
open Insertion.Radial (radius_face)
open Fixed.Shell.Plane (radius_sub)

variable {a δ : ℝ} {x : Config 2 k} {y : Config 2 m} {o p v : Point 2}

theorem compact_spaced {L : Set (Config 2 n)} (hL : IsCompact L)
    (hd : ∀ v ∈ L, Function.Injective v) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ v ∈ L, Spaced (16*a) v := by
  let f := fun v : Config 2 n => fun i j =>
    if i = j then (0:ℝ) else (radius (v i - v j))⁻¹
  have hp : ∀ v ∈ L, ∀ i j, i ≠ j → 0 < radius (v i - v j) :=
    fun v hv _ _ h => radius_pos (sub_ne_zero.mpr (fun he => h (hd v hv he)))
  have hf : ContinuousOn f L := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    by_cases he : i = j
    · simp only [f,ite_eq_left he]
      exact continuousOn_const
    · simp only [f,ite_eq_right he]
      have hv : Continuous (fun v : Config 2 n => v i - v j) := by fun_prop
      exact (continuous_radius.comp hv).continuousOn.inv₀ fun v h => (hp v h i j he).ne'
  obtain ⟨C,hC⟩ := hL.exists_bound_of_continuousOn hf
  have he : 0 < |C| + 1 := by positivity
  refine ⟨(|C|+1)⁻¹ / 16, by positivity, ?_, ?_⟩
  · have hb := (inv_le_one₀ he).mpr (le_add_of_nonneg_left (abs_nonneg C))
    linarith
  intro v hv i j hij
  have hi := (norm_le_pi_norm (f v i) j).trans
    ((norm_le_pi_norm (f v) i).trans (hC v hv))
  simp only [f,ite_eq_right hij,Real.norm_eq_abs] at hi
  have hu : (radius (v i - v j))⁻¹ ≤ |C| + 1 :=
    (le_abs_self _).trans (hi.trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))
  have hv' := (inv_le_comm₀ (hp v hv i j hij) he).mp hu
  linarith

theorem Spaced.data {v : Config 2 (k+m)} (hv : Spaced (16*a) v) (ha : 0 < a) :
    SpacingData a a (v ∘ Fin.castAdd m) (v ∘ Fin.natAdd k) := by
  refine ⟨ha,le_rfl,?_,?_,?_⟩
  · intro i j h
    exact hv _ _ (fun e => h (Fin.ext (congrArg (fun u : Fin (k+m) => u.val) e)))
  · intro i j h
    have he : Fin.natAdd k i ≠ Fin.natAdd k j := by
      intro he
      have he' : k + i.val = k + j.val := congrArg (fun u : Fin (k+m) => u.val) he
      exact h (Fin.ext (Nat.add_left_cancel he'))
    exact (by linarith : a ≤ 16*a).trans (hv _ _ he)
  · intro i j
    have he : Fin.castAdd m i ≠ Fin.natAdd k j := by
      intro he
      have he' : i.val = k + j.val := congrArg (fun u : Fin (k+m) => u.val) he
      omega
    exact (by linarith : 8*a ≤ 16*a).trans (hv _ _ he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple
end
