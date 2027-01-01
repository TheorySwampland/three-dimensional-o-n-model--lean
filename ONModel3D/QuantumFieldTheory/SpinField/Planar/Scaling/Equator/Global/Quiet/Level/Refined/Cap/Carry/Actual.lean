module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Carry.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Vector

/-! At a common enclosing disk, exact linear identities of exterior readings are identities of the transported Hilbert vectors. One may then evaluate them against any fixed vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Carry

open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open Cap.Row (self opposite)
open Cap.Local (response)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open Filter Set
open scoped Topology Real InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B D M : VonNeumannAlgebra H} {Ω x y z : H} {V : Motion H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {r : Cyclic D Ω} {t : Cyclic D.commutant Ω}
    {F G : H → ℝ}

open Twist.Price (Actual zero_of_reads)

theorem actual (hi : D ≤ B) (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (h : Actual r t F x) : Actual u v F (enlarge hi r t u v x) := by
  obtain ⟨Y,hY⟩ := h.limit
  refine ⟨mem_closure_iff_seq_limit.mpr ⟨_,fun n => ⟨widen hi (Y n),rfl⟩,?_⟩,
    reads hi u v h.reads⟩
  exact (((enlarge hi r t u v).continuous.tendsto _).comp hY).congr fun n =>
    quarter_widen hi r t u v (Y n)

theorem moved (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (he : conjugate V D = B) (hv : V Ω = Ω) (h : Actual r t F x) :
    Actual u v (F ∘ V.symm) (V x) := by
  obtain ⟨Y,hY⟩ := h.limit
  refine ⟨mem_closure_iff_seq_limit.mpr ⟨_,fun n => ⟨move he (Y n),rfl⟩,?_⟩,
    move_reads u v he hv h.reads⟩
  exact ((V.continuous.tendsto _).comp hY).congr fun n => move_quarter r t u v he hv (Y n)

variable {β : Type} [Fintype β] {f : β → H → ℝ} {w : β → H}

theorem cancel (c : β → ℝ) (h : ∀ i, Actual u v (f i) (w i))
    (hz : ∀ Y : self B.commutant, ∑ i, c i * response (f i) Ω (Y.val Ω) = 0) :
    Signal.total c w = 0 := by
  have ha : Signal.total c w ∈ (LinearMap.range (Row.quarter u v)).topologicalClosure := by
    let L := (LinearMap.range (Row.quarter u v)).topologicalClosure
    refine L.sum_mem fun i _ => ?_
    rw [Complex.coe_smul]
    exact L.smul_mem _ (h i).in_range
  refine zero_of_reads ha fun Y => ?_
  rw [← inner_conj_symm,Complex.conj_re]
  refine Eq.trans (Signal.pair (z := w) (w := opposite u v Y) (F := fun i =>
    response (f i) Ω (Y.val Ω)) c ?_).symm (hz Y)
  intro i
  rw [(h i).reads Y,← inner_conj_symm (w i),Complex.conj_re]

theorem evaluate (c : β → ℝ) (h : ∀ i, Actual u v (f i) (w i))
    (hz : ∀ Y : self B.commutant, ∑ i, c i * response (f i) Ω (Y.val Ω) = 0)
    (a : H) : ∑ i, (c i:ℂ) * ⟪a,w i⟫_ℂ = 0 := by
  have he := congrArg (fun y => ⟪a,y⟫_ℂ) (cancel c h hz)
  simpa only [Signal.total,inner_sum,inner_smul_right,inner_zero_right] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Carry
end
