module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Box
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Evaluation.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation.Remote
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Repeated finite projections along an actual orbit incur just the
sum of the full spatial tails. The same enlarged box suffices for
all times and no invariant letter law is used. -/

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

def clipped (hc : Meet.Mixing.Interior K) {κ : ℝ} (hκ : 0 < κ)
    (hq : ∀ j, Lower (q j) κ) (h : N ≤ s) (f : Word A N → ℝ) :=
  Variation.iterate hκ hq (Critical.Cut.box_subset (Tree.le_combine s r))
    (Meet.Terminal.support hc s)
    (fun x => f (Meet.Reading.project (Critical.Cut.box_subset h) x))

open NonGaussian

theorem approximation {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
      {r N s t : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {κ ε B : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ) (h : N ≤ s)
      (f : Word A N → ℝ) (hs : ∀ j < t, K.push (q j) = q (j+1)),
      0 ≤ B → (∀ x, |f x| ≤ B) → ε ≤ δ →
      (∀ i < t, N + 16 ≤ s →
        Tree.Visits ν (q 0).toMeasure id (Tree.power (Meet.Terminal.rule hc) i) s ε) →
      let F := (Hilbert.tests (q 0)).expand (box N) f
      ‖tower (fun j => positive (hq j) hκ) F t hs -
        (Hilbert.tests (q t)).expand (box s) (clipped hc hκ hq h f t)‖ ≤
        t * (C * (1 + (s:ℝ)) * Real.exp (-(c * ((s:ℝ) - N))) * B) := by
  obtain ⟨δ,C,c,hδ,hC,hc,hpred⟩ := prediction hν Current.bounded_twist
  refine ⟨δ,C,c,hδ,hC,hc,?_⟩
  intro A _ _ _ _ r N s t K q κ ε B hc hκ hq h f hs hB hf hε hv F
  let hp := fun j => positive (hq j) hκ
  induction t with
  | zero =>
    have he : F = (Hilbert.tests (q 0)).expand (box s) (clipped hc hκ hq h f 0) :=
      (Hilbert.tests (q 0)).expand_refine (Critical.Cut.box_subset h) f
    rw [tower,he,sub_self,norm_zero,Nat.cast_zero,zero_mul]
  | succ t ih =>
    have hs' : ∀ i < t, K.push (q i) = q (i+1) := fun i hi => hs i (Nat.lt_succ_of_lt hi)
    have h₁ := ih hs' (fun i hi => hv i (Nat.lt_succ_of_lt hi))
    obtain ⟨ho,hg⟩ := predicts hc hp f hs
    have h₂ := hpred (hp (t+1)) (tower hp F (t+1) hs)
      (Tree.le_combine N (Tree.extent r t)) h ho hg hB
      ⟨measurable_of_finite _,hf⟩
      (fun hNs => Meet.Separation.relax (hv t (Nat.lt_succ_self _) hNs) hε)
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (project_le (hp t) (hp (t+1)) (hs t (Nat.lt_succ_self _))
      (Critical.Cut.box_subset (Tree.le_combine s r)) (Meet.Terminal.support hc s)
      (clipped hc hκ hq h f t) (tower hp F t hs')).trans (add_le_add h₁ h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial
end
