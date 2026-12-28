module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Mirrors

/-! The common limiting distribution has positive forms for every axis,
positive diagonal and negative diagonal. No temperature is shared by
distinct mesh indices in the construction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction

open Critical MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (FieldMirror)
open Critical.Rotation Critical.Reconstruction
open scoped Topology

variable {N : ℕ+} {ν : ℕ → ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {n : ℕ}

theorem Joint.form {m : FieldMirror}
    (hr : ∀ j, MirrorState (ν j) m) (hM : Joint ν a M) :
    PositiveForm M m.reflect (half m) := by
  intro k n l f hf h hh
  let q (p : ℕ × ℕ) :=
    ∑ i, ∑ j, jointSum (ν p.1) (a p.1) (box p.2) (Fin.append (l i) (l j)) (h i j)
  have hq : Tendsto q jointFilter (𝓝 (∑ i, ∑ j, M (n i+n j) (Fin.append (l i) (l j)) (h i j))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hM.tendsto _ _ _
  have hp (p) : (q p).im = 0 ∧ 0 ≤ (q p).re := (hr p.1).finite _ _ k n l f hf h hh
  exact ⟨tendsto_nhds_unique_of_eventuallyEq (Complex.continuous_im.continuousAt.tendsto.comp hq)
    tendsto_const_nhds (Eventually.of_forall fun p => (hp p).1),
    ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hq)
      (Eventually.of_forall fun p => (hp p).2)⟩

theorem Joint.bounded (h : Joint ν a M) : BoundedProducts M := by
  intro n m l q f g
  refine ⟨4 * Real.sqrt (Critical.wordSquare M l f * Critical.wordSquare M q g) + ‖M n l f * M m q g‖,
    fun v => ?_⟩
  exact (norm_le_norm_sub_add _ (M n l f * M m q g)).trans
    (add_le_add_left (h.clusterGap_le l q f g v) _)

theorem Joint.space (h : Joint ν a M) {m : FieldMirror} (hr : ∀ j, MirrorState (ν j) m) :
    Reflected M m :=
  ⟨h.form hr, m.reflect_involutive, fun _ => h.translation, h.bounded⟩

theorem Joint.mirrors (h : Joint ν a M) : JointMirrors M :=
  ⟨fun i => h.space (fun k => MirrorState.axis (h.rows k).reflected i),
    fun i j hij => h.space (fun k => MirrorState.diagonal (h.rows k).reflected i j hij),
    fun i j hij => h.space (fun k => MirrorState.negativeDiagonal (h.rows k).reflected i j hij)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction
