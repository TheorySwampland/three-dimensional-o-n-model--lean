module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift.Diagonal
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Use two radial steps to obtain positive multipliers even
without a separate positivity assumption. This works also on
a zero-dimensional band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift

open Filter
open scoped Topology

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] {T : U →L[ℝ] U}

theorem spectral (hs : T.toLinearMap.IsSymmetric) (hi : Function.Injective T) :
    ∃ e : OrthonormalBasis (Fin (Module.finrank ℝ U)) ℝ U, ∃ d,
      Diagonal e.toBasis d (T^2) := by
  let e := hs.eigenvectorBasis rfl
  let d := hs.eigenvalues rfl
  refine ⟨e,fun i => (d i)^2,fun i => ?_,fun x i => ?_⟩
  · apply sq_pos_of_ne_zero
    intro hz
    have he : T (e i) = d i • e i := hs.apply_eigenvectorBasis rfl i
    rw [hz,zero_smul] at he
    exact (hs.hasEigenvector_eigenvectorBasis rfl i).2 (hi (he.trans (map_zero _).symm))
  rw [e.coe_toBasis_repr_apply,e.coe_toBasis_repr_apply,pow_two,mul_apply_eq_comp]
  have he (x : U) : e.repr (T x) i = d i * e.repr x i :=
    hs.eigenvectorBasis_apply_self_apply rfl x i
  rw [he,he,pow_two,mul_assoc]

theorem filtration (hs : T.toLinearMap.IsSymmetric) (hi : Function.Injective T) :
    ∃ F : ℕ → Submodule ℝ U, F 0 = ⊤ ∧ F (Module.finrank ℝ U) = ⊥ ∧
      ∀ R : ℕ → U →L[ℝ] U, (∀ n x, R (n+1) ((T^2) x) = (T^2) (R n x)) →
      (∀ x, Tendsto (fun n => R n x) atTop (𝓝 x)) →
      ∀ a, ∀ x ∈ F a, x - R 0 x ∈ F (a+1) := by
  obtain ⟨e,d,h⟩ := spectral hs hi
  refine ⟨flag e.toBasis d,flag_zero _ _,?_,fun R hR hr a x hx => h.flag_step R hR ?_ hx⟩
  · simpa only [Fintype.card_fin] using flag_end e.toBasis d
  intro i j
  have hu := (tendsto_const_nhds (x := e.toBasis j)).sub (hr (e.toBasis j))
  rw [sub_self] at hu
  have ht := (e.toBasis.coord i).continuous_of_finiteDimensional
  have he := (ht.tendsto 0).comp hu
  rw [map_zero] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift
end
