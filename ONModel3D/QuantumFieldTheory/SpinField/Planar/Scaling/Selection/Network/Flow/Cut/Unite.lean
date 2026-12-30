module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Synthesis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Approach
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Analysis.Normed.Operator.Prod

/-! Put the two groups of labels in a single finite list. The first columns use the inverse pairing, the second the prescribed weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter
open scoped Topology

variable {κ ι I E P : Type*} [Fintype κ] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l : Filter I}

def unpack (κ ι : Type*) : (κ ⊕ ι → ℝ) ≃L[ℝ] (κ → ℝ) × (ι → ℝ) :=
  ContinuousLinearEquiv.sumPiEquivProdPi ℝ κ ι (fun _ => ℝ)

def pack (D : (κ → ℝ) →L[ℝ] κ → ℝ) (w : ι → ℝ) :
    ((κ → ℝ) × (ι → ℝ)) →L[ℝ] κ ⊕ ι → ℝ :=
  (unpack κ ι).symm.toContinuousLinearMap.comp (D.prodMap (diagonal w))

theorem pack_tendsto {D : I → (κ → ℝ) →L[ℝ] κ → ℝ} {D₀ : (κ → ℝ) →L[ℝ] κ → ℝ}
    (h : Tendsto D l (𝓝 D₀)) (w : ι → ℝ) :
    Tendsto (fun i => pack (D i) w) l (𝓝 (pack D₀ w)) := by
  let L := ContinuousLinearMap.prodMapL ℝ (κ → ℝ) (κ → ℝ) (ι → ℝ) (ι → ℝ)
  have ht : Tendsto (fun i => L (D i,diagonal w)) l (𝓝 (L (D₀,diagonal w))) :=
    (L.continuous.tendsto _).comp (h.prodMk_nhds tendsto_const_nhds)
  exact tendsto_comp (tendsto_const_nhds (x := (unpack κ ι).symm.toContinuousLinearMap)) ht

omit [Fintype κ] [Fintype ι] in
theorem combine_output [Fintype κ] [Fintype ι] (u : P → E) (d : κ → P) (x : ι → P) :
    (probe (u ∘ d)).prod (probe (u ∘ x)) =
      (unpack κ ι).toContinuousLinearMap.comp (probe (u ∘ Sum.elim d x)) := by
  apply ContinuousLinearMap.ext
  intro y
  rfl

theorem combine_input (u : P → E) (c : κ → P) (x : ι → P)
    (D : (κ → ℝ) →L[ℝ] κ → ℝ) (w : ι → ℝ) :
    ((synth (u ∘ c)).comp D).coprod (weighted (u ∘ x) w) =
      (synth (u ∘ Sum.elim c x)).comp (pack D w) := by
  apply ContinuousLinearMap.ext
  intro z
  change synth (u ∘ c) (D z.1) + synth (u ∘ x) (diagonal w z.2) =
    synth (u ∘ Sum.elim c x) (pack D w z)
  rw [synth_apply,synth_apply,synth_apply,Fintype.sum_sum_type]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
