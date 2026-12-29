module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Adjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Stationary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Evaluation

/-! Full posteriors on a finite stretch of a moving orbit. The two
laws at each step have their own Hilbert spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial

open Filter MeasureTheory Reference
open Meet.Reading
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {r N s t : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A}

def tower (hq : ∀ i S x, 0 < entries (q i) S x) (F : Hilbert (q 0)) :
    ∀ t : ℕ, (∀ i < t, K.push (q i) = q (i+1)) → Hilbert (q t)
  | 0, _ => F
  | t+1, hs => Reverse.posterior (Hilbert.sample (q t) (hq t)) (hs t (Nat.lt_succ_self _))
      (tower hq F t (fun i hi => hs i (Nat.lt_succ_of_lt hi)))

theorem compose (hc : Meet.Mixing.Interior K) (hq : ∀ i S x, 0 < entries (q i) S x)
    (F : Hilbert (q 0)) (hs : ∀ i < t+1, K.push (q i) = q (i+1)) :
    let T := Tree.power (Meet.Terminal.rule hc) t
    Tree.Output T (q 0).toMeasure (q (t+1)).toMeasure ∧
      Tree.Adjoint T (q 0).toMeasure (q (t+1)).toMeasure F (tower hq F (t+1) hs) := by
  induction t with
  | zero => exact ⟨output hc (hs 0 (by decide)), adjoint hc (hq 0) (hs 0 (by decide)) F⟩
  | succ t ih =>
    have hh : ∀ i < t+1, K.push (q i) = q (i+1) :=
      fun i hi => hs i (Nat.lt_succ_of_lt hi)
    obtain ⟨ho,ha⟩ := ih hh
    have hk := hs (t+1) (Nat.lt_succ_self _)
    exact ⟨Tree.output_iff.mpr ((Tree.output_iff.mp ho).comp (Tree.output_iff.mp (output hc hk))),
      ha.comp (adjoint hc (hq (t+1)) hk (tower hq F (t+1) hh))⟩

theorem predicts (hc : Meet.Mixing.Interior K) (hq : ∀ i S x, 0 < entries (q i) S x)
    (f : Word A N → ℝ) (hs : ∀ i < t+1, K.push (q i) = q (i+1)) :
    let T := Tree.power (Meet.Terminal.rule hc) t
    let F := (Hilbert.tests (q 0)).expand (box N) f
    Tree.Output T (q 0).toMeasure (q (t+1)).toMeasure ∧
      Tree.Predicts T (q 0).toMeasure (q (t+1)).toMeasure f (tower hq F (t+1) hs) := by
  intro T F
  obtain ⟨ho,ha⟩ := compose hc hq F hs
  refine ⟨ho,Tree.Adjoint.predicts ?_⟩
  filter_upwards [ha] with M hM v
  rw [hM]
  exact Finset.sum_congr rfl fun w _ =>
    congrArg (· * (Tree.transition T w).mass v)
      (integral_congr_ae (ae_restrict_of_ae (Meet.Terminal.evaluate_word (q 0) (box N) f)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial
end
