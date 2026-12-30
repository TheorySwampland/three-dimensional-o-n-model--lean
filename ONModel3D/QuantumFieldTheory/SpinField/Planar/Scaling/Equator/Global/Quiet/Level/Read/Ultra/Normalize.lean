module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Open.Bound
import Mathlib.Tactic.Linarith

/-! Normalizing a nonzero ultraproduct vector is compatible with
choosing unit vectors in every component. The original component
masses converge even if some components vanish. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Lift

open Filter Mix Equator.Loop.Time.Light
open scoped Topology

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] {U : Ultrafilter ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : H →ₗᵢ[ℂ] Ultra.Space U E} {X : Ultra.sections E} {x : H}

theorem normalized (hX : Ultra.vector U X = J x) (hx : x ≠ 0)
    (Ω : Ultra.sections E) (hΩ : ∀ i, ‖Ω.val i‖ = 1) :
    ∃ Y : Ultra.sections E, Ultra.vector U Y = J (direction x) ∧
      (∀ i, ‖Y.val i‖ = 1) ∧ ∀ᶠ i in U, Y.val i = direction (X.val i) := by
  classical
  let y (i : ι) := if X.val i = 0 then Ω.val i else direction (X.val i)
  have hy (i : ι) : ‖y i‖ = 1 := by
    unfold y
    split_ifs with h
    · exact hΩ i
    exact norm_direction h
  let Y : Ultra.sections E := ⟨y,1,fun i => (hy i).le⟩
  have h (i : ι) : (‖X.val i‖:ℂ) • Y.val i = X.val i := by
    change (‖X.val i‖:ℂ) • y i = _
    by_cases he : X.val i = 0
    · simp [he]
    simp only [y,ite_eq_right he]
    exact smul_inv_smul₀ (by exact_mod_cast (norm_ne_zero_iff.mpr he)) _
  have ht := Ultra.norm_vector U X
  rw [hX,J.norm_map] at ht
  refine ⟨Y,?_,hy,?_⟩
  · have he : (‖x‖:ℂ) • Ultra.vector U Y = J x := by
      rw [← hX,← map_smul,← sub_eq_zero,← map_sub,← norm_eq_zero]
      refine tendsto_nhds_unique (Ultra.norm_vector U _) ?_
      have hh := ((tendsto_const_nhds (x := ‖x‖)).sub ht).abs
      rw [sub_self,abs_zero] at hh
      refine hh.congr fun i => ?_
      change |‖x‖ - ‖X.val i‖| = ‖(‖x‖:ℂ) • Y.val i - X.val i‖
      have he' : (‖x‖:ℂ) • Y.val i - X.val i = (↑(‖x‖ - ‖X.val i‖) : ℂ) • Y.val i := by
        rw [Complex.ofReal_sub,sub_smul,h]
      rw [he',norm_smul,Complex.norm_real,Real.norm_eq_abs,show ‖Y.val i‖ = 1 from hy i,mul_one]
    rw [direction,map_smul,← he,inv_smul_smul₀]
    exact_mod_cast norm_ne_zero_iff.mpr hx
  filter_upwards [ht.eventually_const_lt (norm_pos_iff.mpr hx)] with i hi
  exact ite_eq_right (norm_pos_iff.mp hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Lift
