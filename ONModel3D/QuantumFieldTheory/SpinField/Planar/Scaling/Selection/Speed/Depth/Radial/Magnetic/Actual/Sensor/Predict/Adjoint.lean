module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict.Fixed
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Ring

/-! The adjoint of the actual predictor acts on a finite word by
the block rule alone. Consequently the adjoints also preserve
convergence through common finite tests. -/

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
open ContinuousLinearMap (adjoint)
open Meet.Reading (event measurable_event)
open Meet.Reading.Reverse (posterior)
open UniqueCFT.Report (Law)
open scoped RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel m A} {p q : Letters A} {S : Finset Site}

def lift (K : Channel m A) (p : Letters A) (S : Finset Site) (f : (↥S → A) → ℝ) : Hilbert p :=
  (Hilbert.tests p).expand (K.support S) fun x => (K.block S x).mean f

theorem word_inner (S : Finset Site) (x : ↥S → A) (g : Hilbert p) :
    ⟪(Hilbert.tests p).word S x,g⟫ = ∫ z in event S x, g z ∂p.toMeasure :=
  L2.inner_indicatorConstLp_one (measurable_event S x) (measure_ne_top _ _) g

variable [Nonempty A] (hp : ∀ S x, 0 < entries p S x) (hk : K.push p = q)

def pull := adjoint (posterior (Hilbert.sample p hp) hk)

theorem pull_le (g : Hilbert q) : ‖pull hp hk g‖ ≤ ‖g‖ := by
  refine ((pull hp hk).le_opNorm g).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [pull,adjoint.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact Meet.Reading.Reverse.norm _ _ x

theorem pull_expand (S : Finset Site) (f : (↥S → A) → ℝ) :
    pull hp hk ((Hilbert.tests q).expand S f) = lift K p S f := by
  apply ext_inner_right ℝ
  intro g
  rw [pull,ContinuousLinearMap.adjoint_inner_left,lift]
  simp only [Meet.Reading.Tests.expand,sum_inner,real_inner_smul_left,word_inner]
  simp_rw [Spatial.column hp hk (show K.support S ⊆ K.support S from le_rfl)]
  simp only [Law.mean,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change f y * (_ * (K.block S x).mass y) = _ * _
  ring

variable {σ : Type*} {l : Filter σ} {P Q : σ → Letters A}

theorem lift_follows (hk : K.push p = p) (hP : ∀ t S x, 0 < entries (P t) S x)
    (h : ∀ᶠ t in l, K.push (P t) = Q t)
    {S : σ → Finset Site} {f : ∀ t, (↥(S t) → A) → ℝ} {g : Hilbert p}
    (hf : Follows l Q p (fun t => (Hilbert.tests (Q t)).expand (S t) (f t)) g) :
    Follows l P p (fun t => lift K (P t) (S t) (f t)) (adjoint (step hk) g) := by
  intro ε hε
  obtain ⟨V,F,G,h₁,h₂,h₃⟩ := hf ε hε
  refine ⟨K.support V,fun t x => (K.block V x).mean (F t),fun x => (K.block V x).mean G,
    fun x => ?_,?_,?_⟩
  · simp only [Law.mean]
    exact tendsto_finsetSum _ fun y _ => (h₁ y).const_mul _
  · filter_upwards [h,h₂] with t ht h₂
    change ‖lift K (P t) (S t) (f t) - lift K (P t) V (F t)‖ ≤ ε
    rw [← pull_expand (hP t) ht,← pull_expand (hP t) ht,← map_sub]
    exact (pull_le _ _ _).trans h₂
  · let h₀ := Meet.Reading.Reverse.positive hk
    change ‖pull h₀ hk g - lift K p V G‖ ≤ ε
    rw [← pull_expand h₀ hk,← map_sub]
    exact (pull_le _ _ _).trans h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict
end
