module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict.Adjoint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Cross
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Reverse
import Mathlib.Tactic.Positivity

/-! The vector representing the conditional covariance is a difference
of two consecutive predictions. Its limit is the stationary difference
with the second prediction pulled back to the fine level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project cubes)
open Meet.Reading.Orbit (step source)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Spatial (clipped)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows follows_expand)
open Chain.Scale.Report.Gain
open scoped Classical Topology
open UniqueCFT.Report (Law)
open Meet.Taylor (table kernel)
open ContinuousLinearMap (adjoint)
open Chain.Scale.Report.Gain.Interior (pairing)
open scoped RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N s : ℕ} {K : Channel (width m) A} {q : ℕ → Letters A} {κ : ℝ}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
    (hs : N ≤ s) (f : Word A N → ℝ)

def defect (j : ℕ) : Hilbert (q j) :=
  (Hilbert.tests (q j)).expand (box s) (clipped hc hκ hq hs f j) -
    lift K (q j) (box s) (clipped hc hκ hq hs f (j+1))

theorem defect_pair (j : ℕ) (G : Word A (Tree.combine s m) → ℝ) :
    pairing hc (positive (hq j) hκ) s (clipped hc hκ hq hs f j) G =
      ⟪defect hc hκ hq hs f j,(Hilbert.tests (q j)).expand (box (Tree.combine s m)) G⟫ := by
  let h := Critical.Cut.box_subset (Tree.le_combine s m)
  let hK := Meet.Terminal.support hc s
  let u := clipped hc hκ hq hs f j
  let P := table (q j) (positive (hq j) hκ) (box (Tree.combine s m))
  let W := kernel hK
  rw [defect,lift,inner_sub_left,
    Meet.Reading.Tests.expand_refine _ h,Meet.Reading.Tests.expand_refine _ hK,
    ← Meet.Fisher.expand_pair (positive (hq j) hκ),
    ← Meet.Fisher.expand_pair (positive (hq j) hκ)]
  exact Variation.covariance P W G (fun x => u (project h x))

theorem defect_norm (hf : ∀ x, |f x| ≤ 1) (j : ℕ) : ‖defect hc hκ hq hs f j‖ ≤ 2 := by
  have he {V : Finset Site} (g : (↥V → A) → ℝ) (hg : ∀ x, |g x| ≤ 1) :
      ‖(Hilbert.tests (q j)).expand V g‖ ≤ 1 := by
    let P := table (q j) (positive (hq j) hκ) V
    rw [← Meet.Fisher.expand_second (positive (hq j) hκ)]
    refine Real.sqrt_le_iff.mpr ⟨zero_le_one,?_⟩
    refine (P.mean_mono (fun x => ?_)).trans_eq (P.mean_const (1^2))
    exact (sq_abs (g x)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hg x) 2)
  have hu (i) : ∀ x, |clipped hc hκ hq hs f i x| ≤ 1 :=
    Variation.bound hκ hq (Critical.Cut.box_subset (Tree.le_combine s m))
      (Meet.Terminal.support hc s) (fun x => f (project (Critical.Cut.box_subset hs) x))
      (fun _ => hf _) i
  rw [defect,lift]
  refine (norm_sub_le _ _).trans ((add_le_add (he _ (hu j)) (he _ ?_)).trans_eq (by norm_num))
  exact fun x => Law.abs_mean_bound _ (hu (j+1))

section
variable [Nonempty A] {p : Letters A} {σ : Type*} {l : Filter σ} {S : σ → ℕ}
    {Q : σ → ℕ → Letters A} (hQ : ∀ t j, Lower (Q t j) κ)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ : ℝ}

def stationary (hk : K.push p = p) (f : Word A N → ℝ) (j : ℕ) : Hilbert p :=
  (step hk ^ j) ((Hilbert.tests p).expand (box N) f) -
    adjoint (step hk) ((step hk ^ (j+1)) ((Hilbert.tests p).expand (box N) f))

theorem Uniform.defect_follows (h : Uniform ν η) (hδ : δ ≤ η) (hk : K.push p = p)
    (hp : Lower p κ) (hf : ∀ x, |f x| ≤ 1) (hS : ∀ t, N ≤ S t) (ht : Tendsto S l atTop)
    (hw : ∀ j, Words l (fun t => Q t j) p) (ha : Along l ν hc κ δ Q) (j : ℕ) :
    Follows l (fun t => Q t j) p
      (fun t => defect hc hκ (hQ t) (hS t) f j) (stationary hk f j) := by
  have hu := h.moving hc hκ hp f hQ hδ hk hf hS ht hw ha
  have hstep : ∀ᶠ t in l, K.push (Q t j) = Q t (j+1) := by
    filter_upwards [ha j] with t h₁
    obtain ⟨_,_,_,_,_,_,hj,I⟩ := h₁
    exact (I.step j hj).2
  exact (hu j).sub (lift_follows hk (fun t => positive (hQ t j) hκ) hstep (hu (j+1)))

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict
end
