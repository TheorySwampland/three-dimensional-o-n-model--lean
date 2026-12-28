module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Bound

/-!
# Modular motion and inversion from the first two-point law

The ordered spacetime two-point function fixes both pieces of the
one-leg modular data. The proof transports compact real windows by
the actual diamond flow and uses only scalar holomorphic kernels.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom
open UniqueCFT.Entropy.PulseWord.Algebra Inversion

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {J : JointField 2 E (Fin 2)}
    {Δ c : ℝ} {θ : Conjugation E}

theorem Inversion.TwoPoint.transport (ht : TwoPoint J Δ c) (hΔ : 0 ≤ Δ) :
    Transport Δ c Shift.core := by
  intro f hf
  refine ⟨Shift.action Δ hf, Shift.action_zero Δ hf, Shift.action_inside Δ hf,
    fun t => (Shift.invariant t ht hf).le, Shift.germ Δ hf, fun g hg => ?_⟩
  exact ⟨Shift.matrix Δ c g hf, Shift.analytic_matrix ht hg hf, Shift.continuous_matrix ht hΔ hg hf,
    Shift.matrix_bound ht hΔ hg hf, Shift.matrix_real Δ c g hf, Shift.matrix_upper Δ c hg hf,
    Shift.matrix_top ht hg hf⟩

theorem Sector.of_twoPoint (S : Sector J region H) (ht : TwoPoint J Δ c) (hΔ : 0 ≤ Δ) :
    S.Continues Δ Shift.core ∧ S.HalfTurn Δ c :=
  S.of_transport ht (ht.transport hΔ) Set.inter_subset_left

theorem Sector.inverts_of_twoPoint (S : Sector J region H) (ht : TwoPoint J Δ c)
    (hΔ : 0 ≤ Δ) (hr : Reverses J θ) : S.Inverts future Δ θ :=
  (S.of_twoPoint ht hΔ).2.inverts ht hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
