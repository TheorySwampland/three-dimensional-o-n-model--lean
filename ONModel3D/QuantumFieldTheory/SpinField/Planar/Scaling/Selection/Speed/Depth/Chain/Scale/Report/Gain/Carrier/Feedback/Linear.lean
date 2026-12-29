module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Substitute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Feedback.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Endpoint.Center

/-! The feedback is linear in the clipped test and in the local
energy. Adding a constant to the test has no effect. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback

open Finset Reference
open Meet.Reading (Hilbert positive project)
open Meet.Taylor (table kernel)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gain.Interior (pairing)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N s : ℕ} {K : Channel (width r) A}

private theorem iterate_sub {b : ℕ} {U : Channel b A} {S V : Finset Site} {q : ℕ → Letters A}
    {κ : ℝ} (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ) (h : S ⊆ V) (hU : U.support S ⊆ V)
    (f g : (↥S → A) → ℝ) (t : ℕ) :
    Variation.iterate hκ hq h hU (f - g) t =
      Variation.iterate hκ hq h hU f t - Variation.iterate hκ hq h hU g t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext y
    change Variation.predict (positive (hq t) hκ) h hU (Variation.iterate hκ hq h hU (f-g) t) y =
      Variation.predict (positive (hq t) hκ) h hU (Variation.iterate hκ hq h hU f t) y -
        Variation.predict (positive (hq t) hκ) h hU (Variation.iterate hκ hq h hU g t) y
    rw [ih]
    exact Law.mean_sub _ _ _

private theorem iterate_smul {b : ℕ} {U : Channel b A} {S V : Finset Site} {q : ℕ → Letters A}
    {κ : ℝ} (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ) (h : S ⊆ V) (hU : U.support S ⊆ V)
    (f : (↥S → A) → ℝ) (c : ℝ) (t : ℕ) :
    Variation.iterate hκ hq h hU (c • f) t = c • Variation.iterate hκ hq h hU f t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext y
    change Variation.predict (positive (hq t) hκ) h hU (Variation.iterate hκ hq h hU (c • f) t) y =
      c * Variation.predict (positive (hq t) hκ) h hU (Variation.iterate hκ hq h hU f t) y
    rw [ih]
    exact Law.mean_const_mul _ _ _

section
variable {q : ℕ → Letters A} {κ : ℝ}

theorem clipped_sub (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (h : N ≤ s) (f g : Word A N → ℝ) (t : ℕ) :
    Spatial.clipped hc hκ hq h (f-g) t =
      Spatial.clipped hc hκ hq h f t - Spatial.clipped hc hκ hq h g t :=
  iterate_sub hκ hq (Critical.Cut.box_subset (Tree.le_combine s r))
    (Meet.Terminal.support hc s) (fun x => f (project (Critical.Cut.box_subset h) x))
    (fun x => g (project (Critical.Cut.box_subset h) x)) t

theorem clipped_smul (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (h : N ≤ s) (f : Word A N → ℝ) (c : ℝ) (t : ℕ) :
    Spatial.clipped hc hκ hq h (c • f) t = c • Spatial.clipped hc hκ hq h f t :=
  iterate_smul hκ hq (Critical.Cut.box_subset (Tree.le_combine s r))
    (Meet.Terminal.support hc s) (fun x => f (project (Critical.Cut.box_subset h) x)) c t

end

variable {q : Letters A}

theorem pairing_sub (hc : Meet.Mixing.Interior K) (hq : ∀ W x, 0 < entries q W x) (s : ℕ)
    (F F' : Word A s → ℝ) (G : Word A (Tree.combine s r) → ℝ) :
    pairing hc hq s (F-F') G = pairing hc hq s F G - pairing hc hq s F' G :=
  map_sub (Meet.Coefficient.feedback (table q hq (box (Tree.combine s r)))
    (kernel (Meet.Terminal.support hc s)) G) _ _

theorem pairing_smul (hc : Meet.Mixing.Interior K) (hq : ∀ W x, 0 < entries q W x) (s : ℕ)
    (F : Word A s → ℝ) (c : ℝ) (G : Word A (Tree.combine s r) → ℝ) :
    pairing hc hq s (c • F) G = c * pairing hc hq s F G :=
  map_smul (Meet.Coefficient.feedback (table q hq (box (Tree.combine s r)))
    (kernel (Meet.Terminal.support hc s)) G) _ _

theorem pairing_const (hc : Meet.Mixing.Interior K) (hq : ∀ W x, 0 < entries q W x) (s : ℕ)
    (c : ℝ) (G : Word A (Tree.combine s r) → ℝ) :
    pairing hc hq s (fun _ => c) G = 0 := by
  unfold pairing
  rw [Variation.covariance]
  simp only [Law.mean_const,sub_self]

theorem pairing_center {q : ℕ → Letters A} {κ : ℝ}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (h : N ≤ s) (f : Word A N → ℝ) (c : ℝ) (t : ℕ) (G : Word A (Tree.combine s r) → ℝ) :
    pairing hc (positive (hq t) hκ) s (Spatial.clipped hc hκ hq h (fun x => f x-c) t) G =
      pairing hc (positive (hq t) hκ) s (Spatial.clipped hc hκ hq h f t) G := by
  rw [Spatial.clipped_sub_const]
  exact (pairing_sub hc _ s _ (fun _ => c) G).trans (by rw [pairing_const,sub_zero])

theorem pairing_norm (hc : Meet.Mixing.Interior K) (hq : ∀ W x, 0 < entries q W x) (s : ℕ)
    (F : Word A s → ℝ) (G : Word A (Tree.combine s r) → ℝ) :
    |pairing hc hq s F G| ≤ 2 * ‖(Hilbert.tests q).expand (box s) F‖ *
      Meet.Mixing.second q (box (Tree.combine s r)) G := by
  have h := Gain.Interior.change hc hq s F (fun _ => 0) G
  have hz : (Hilbert.tests q).expand (box s) (fun _ => 0) = 0 := by
    simp only [Meet.Reading.Tests.expand,zero_smul,sum_const_zero]
  rw [hz,sub_zero] at h
  exact (congrArg abs ((congrArg (fun z => pairing hc hq s F G - z)
    (pairing_const hc hq s 0 G)).trans (sub_zero _))).symm.trans_le h

theorem pairing_sum {I : Type*} (S : Finset I) (hc : Meet.Mixing.Interior K)
    (hq : ∀ W x, 0 < entries q W x) (s : ℕ) (F : Word A s → ℝ)
    (G : I → Word A (Tree.combine s r) → ℝ) :
    pairing hc hq s F (∑ i ∈ S, G i) = ∑ i ∈ S, pairing hc hq s F (G i) := by
  unfold pairing
  rw [map_sum,_root_.sum_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback
