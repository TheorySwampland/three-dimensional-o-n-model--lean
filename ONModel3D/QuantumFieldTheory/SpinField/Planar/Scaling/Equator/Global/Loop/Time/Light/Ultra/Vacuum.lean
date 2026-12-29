module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Dynamics

/-! # The vacuum in the heat-generated space -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow

open Complex Filter
open scoped Topology

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  (D : Flow E) (U : Ultrafilter ι)

def vacuum (Ω : sections E) (hΩ : ∀ i, D.T i I (Ω.val i) = Ω.val i) : D.regular U :=
  ⟨vector U Ω,D.fixed_mem U hΩ⟩

theorem dynamics_vacuum (Ω : sections E) (hΩ : ∀ i z, D.T i z (Ω.val i) = Ω.val i)
    {z : ℂ} (hz : 0 ≤ z.im) :
    D.dynamics U z (D.vacuum U Ω fun i => hΩ i I) = D.vacuum U Ω fun i => hΩ i I := by
  apply Subtype.ext
  rw [D.dynamics_apply U hz]
  change D.evolution U z (vector U Ω) = vector U Ω
  rw [D.evolution_vector]
  apply vector_eq
  exact .of_forall fun i => by rw [act_apply,D.time_apply hz,hΩ]

theorem vacuum_norm (Ω : sections E) (hΩ : ∀ i, D.T i I (Ω.val i) = Ω.val i)
    (hn : ∀ i, ‖Ω.val i‖ = 1) : ‖D.vacuum U Ω hΩ‖ = 1 := by
  change ‖vector U Ω‖ = 1
  exact tendsto_nhds_unique (norm_vector U Ω) (tendsto_const_nhds.congr fun i => (hn i).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow
end
