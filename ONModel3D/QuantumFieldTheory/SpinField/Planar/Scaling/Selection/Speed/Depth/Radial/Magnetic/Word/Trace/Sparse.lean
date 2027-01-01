module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Result

/-! Every sensed experiment in the narrower interval has subexponential moments for the original jet, uniformly over its private output alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace

open Critical Reference Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Latent (Consistent)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Track (Long)
open Magnetic.Word.Random (Kernel)
open Meet (PositiveScale window depth)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    {K : Channel (width m) A} {U : ℤ → Reference.Expansion ℕ A X}
    {p z : ℕ → ℤ → Letters A} {l L : Filter ℕ} {T N j : ℕ → ℕ}

open Real

theorem Source.sparse [Nonempty A] (h : Source l T K z U) (hn : Narrow l N T)
    (hm : 1 ≤ m) (hc : Meet.Mixing.Interior K) : Survey.Sparse l N K U := by
  intro k p B ε he
  obtain ⟨C,hC,hr⟩ := Route.result hm hc B
  let V (s i : ℕ) : Prop := ∀ x : X, ‖x‖ ≤ 1 →
    ∀ S ⊆ box (Probe.size B i), ∀ {I : Type} [Fintype I] (F : (↥S → A) → I → ℝ),
    ∀ n ≤ B*i, Survey.Sensed K (i^B) n F →
      Survey.sparseCost F U s (-(i:ℤ)) x k p ≤ exp (ε*i)
  refine uniform (P := V) ?_
  intro L hl j hj ht
  filter_upwards [hj.eventually hr,h.cost hl hj (hn.long hl hj ht) k p C hC ε he]
    with s hs hh x hx S hS I _ F n hn hF
  obtain ⟨t,ht,Q,hQ,hp⟩ := hs S hS F n hn hF
  rw [← hQ]
  exact hh t ht _ Q hp x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace
end
