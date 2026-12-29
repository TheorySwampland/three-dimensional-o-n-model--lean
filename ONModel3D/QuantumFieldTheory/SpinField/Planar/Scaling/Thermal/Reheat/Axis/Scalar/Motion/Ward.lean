module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Stream

/-! A compact solenoidal motion that fixes neighborhoods of the
magnetic points gives the weak curl tests for the tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion

open Critical Filter MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

open Stress.Insertion.Radial (Word)

def Ward (Q : FieldLaw 2) (F : Entries) : Prop :=
  ∀ {n : ℕ} (l : Fin n → Fin 2) (v : Velocity), Solenoidal v →
    ∀ (y u : Config 2 n), y ∈ zone v u →
      HasDerivAt (fun t : ℝ => Equator.Magnetic.kernel Q n l (y + t • u)) (force F l v y) 0

variable {Q : FieldLaw 2} {F : Entries}

theorem Ward.orthogonal (h : Ward Q F) : Curl.Orthogonal F := by
  intro a g hg hc hs i j
  have hv : Solenoidal (stream i j g) :=
    ⟨stream_smooth i j hg,stream_compact i j hc,stream_divergence i j hg⟩
  have hz : a.outer ∈ zone (stream i j g) 0 := by
    refine ⟨a.outer_distinct,fun k l => notMem_tsupport_iff_eventuallyEq.mp fun hk => ?_⟩
    have hi : Function.Injective (Fin.cons (a.outer k) a.outer) :=
      hs (stream_support i j g l hk)
    exact (Fin.cons_injective_iff.mp hi).1 ⟨k,rfl⟩
  have he := h a.label _ hv _ _ hz
  simp only [smul_zero,add_zero] at he
  have ha := he.unique (hasDerivAt_const (0:ℝ) _)
  refine Eq.trans (integral_congr_ae ?_) ha
  exact Eventually.of_forall fun x => (stream_pairing i j hg _ x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion
end
