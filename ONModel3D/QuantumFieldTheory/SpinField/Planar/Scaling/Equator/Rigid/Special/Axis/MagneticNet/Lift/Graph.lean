module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Strong
public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics
import UniqueCFT.Analysis.Modular.Core
import UniqueCFT.Analysis.Modular.Generation.Motion

/-! Modular transport through an embedded sector. Strong lifting
on one side supplies the forward Tomita graph inclusion, and
compression on that side supplies the adjoint inclusion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion Filter

variable {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : E →ₗᵢ[ℂ] H} {N : VonNeumannAlgebra E} {M : VonNeumannAlgebra H}
    {Ω : E} {Ψ : H}

/-- A bounded comparison of the vacuum pairs suffices on the
original algebra, before taking graph closures. -/
private theorem graph_map (U : E →L[ℂ] H) (hN : StandardAt N Ω) (hM : StandardAt M Ψ)
    (h : ∀ A ∈ N, ∃ B ∈ M, U (A Ω) = B Ψ ∧ U (star A Ω) = star B Ψ)
    (x y : E) (hxy : Graph (standard hN.1 hN.2) x y) :
    Graph (standard hM.1 hM.2) (U x) (U y) := by
  obtain ⟨A,hA,hx,hy⟩ := graph_approx hN.1 hN.2 hxy
  have hu := (U.continuous.tendsto _).comp hx
  have hv := (U.continuous.tendsto _).comp hy
  apply (Graph.closed (standard hM.1 hM.2)).mem_of_tendsto (hu.prodMk_nhds hv)
  apply Eventually.of_forall
  intro n
  obtain ⟨B,hB,h₁,h₂⟩ := h _ (hA n)
  change Graph _ (U (A n Ω)) (U (star (A n) Ω))
  rw [h₁,h₂]
  exact local_graph hM.1 hM.2 hB

theorem modular_transport (hN : StandardAt N Ω) (hM : StandardAt M Ψ) (hΩ : J Ω = Ψ)
    (hl : ∀ B ∈ M.commutant, compress J B ∈ N.commutant)
    (hr : ∀ B ∈ M, compress J B ∈ N) :
    (∀ r x, J (boostAt Ω N r x) = boostAt Ψ M r (J x)) ∧
      ∀ x, (mirror hM).act (J x) = J ((mirror hN).act x) := by
  subst Ψ
  let U := J.toContinuousLinearMap
  have hf := graph_map U hN hM (by
    intro A hA
    obtain ⟨B,hB,_,ha,hb⟩ := strong_lift hM.2
      (fun B hB => VonNeumannAlgebra.mem_commutant_iff.mp (hl B hB) A hA)
    exact ⟨B,hB,(ha Ω).symm,(hb Ω).symm⟩)
  have hb := graph_map U.adjoint hM hN (by
    intro B hB
    refine ⟨compress J B, hr B hB, rfl, ?_⟩
    rw [← compress_star]
    rfl)
  constructor
  · intro r x
    rw [boostAt_eq hN, boostAt_eq hM]
    exact motion_of_graph_pair _ _ U U hf hb (Real.log r) x
  · exact polar_of_graph_pair _ _ U U hf hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
