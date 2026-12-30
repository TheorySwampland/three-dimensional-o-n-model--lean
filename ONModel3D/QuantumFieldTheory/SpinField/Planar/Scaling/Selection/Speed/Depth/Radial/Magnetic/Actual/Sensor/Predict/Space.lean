module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Vector
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Energy
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Space
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Cross
import Mathlib.Tactic.Positivity

/-! Screen each short translated layer by the exterior estimate and
pay for the other layers with the exponential spatial budget. This
gives a summable bound uniform in the clipping radius. -/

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
open NonGaussian Real
open Meet.Restart.Layer (translate)
open Chain.Scale.Report.Gain.Interior (Interval pairing shell outside)
open Chain.Scale.Report.Gain.Carrier (canon Decays layer_size)
open Chain.Scale.Report.Gain.Carrier.Feedback (cutoff layer_norm)
open StatisticalMechanics (moveIndex)
open scoped RealInnerProductSpace

theorem translate_norm {A : Type} [MeasurableSpace A] {p : Letters A} (hp : Homogeneous p)
    (u : Site) (g : Hilbert p) : ‖translate hp u g‖ = ‖g‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (Reference.shift u) _).norm_map g

def Screened (ν : ProbabilityMeasure (SpinConfiguration 2)) (η C ω : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m N s r j T L₀ b a : ℕ} {K : Channel (width m) A} {p q : ℕ → Letters A}
    {κ ε δ : ℝ} {u : Site}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (I : Interval ν hc κ ε L₀ T b a δ p q)
    (hs : N ≤ s), ε ≤ η → j < T → ∀ (hh : Homogeneous (q j)) (f : Word A N → ℝ),
    (∀ x, |f x| ≤ 1) → u ∈ box (3*Tree.combine s m/4) → r ≤ Tree.combine s m/16 →
    8*N+j+40 ≤ radius m u → r ≤ radius m u → ∀ g : Word A r → ℝ,
    |⟪defect hc hκ I.right hs f j,translate hh u ((Hilbert.tests (q j)).expand (box r) g)⟫| ≤
      C * exp (-(ω * radius m u)) * ‖(Hilbert.tests (q j)).expand (box r) g‖

theorem screened {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ C > (0:ℝ), ∃ ω > (0:ℝ), Screened ν η C ω := by
  obtain ⟨η,hη,C,hC,ω,hω,h⟩ := Carrier.Feedback.space hν
  refine ⟨η,hη,C,hC,ω,hω,?_⟩
  intro A _ _ _ _ m N s r j T L₀ b a K p q κ ε δ u hc hκ I hs hε hj hh f hf hu hr hn hr' g
  obtain ⟨hn',hsub⟩ := Carrier.Feedback.beyond hu hr (beyond (by omega) hr')
  let Y := fun y => g (project hsub y ∘ moveIndex u (box r))
  have he : translate hh u ((Hilbert.tests (q j)).expand (box r) g) =
      (Hilbert.tests (q j)).expand (shell m (radius m u) s) Y := by
    rw [Meet.Restart.Layer.translate_expand,Meet.Reading.Tests.expand_refine _ hsub]
    rfl
  have hz := h hc hκ I.right hs hε I.initial I.visits (fun i hi => (I.step i hi).2)
    hj (by omega) (by omega) hn' (by omega) zero_le_one f hf Y
  rw [defect_pair,mul_one,Meet.Fisher.expand_second (positive (I.right j) hκ),← he,
    translate_norm] at hz
  rw [he,Meet.Reading.Tests.expand_refine _ sdiff_subset]
  exact hz

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η C ω d D ε κ δ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m N s r j k T L₀ b a : ℕ} {K : Channel (width m) A} {p q : ℕ → Letters A}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (hs : N ≤ s) {f : Word A N → ℝ} {u : Site}

theorem Screened.translated (h : Screened ν η C ω) (hC : 0 ≤ C) (hω : 0 < ω) (hd : 0 < d)
    (I : Interval ν hc κ ε L₀ T b a δ p q) (hε : ε ≤ η) (hj : j < T)
    (hh : Homogeneous (q j)) (hf : ∀ x, |f x| ≤ 1)
    (hu : u ∈ box (3*Tree.combine s m/4)) (hr : r ≤ Tree.combine s m/16) (g : Word A r → ℝ) :
    |⟪defect hc hκ hq hs f j,translate hh u ((Hilbert.tests (q j)).expand (box r) g)⟫| ≤
      price C ω d N j m u * exp (d*r) * ‖(Hilbert.tests (q j)).expand (box r) g‖ := by
  by_cases hu' : radius m u < 8*N+j+40 ∨ radius m u < r
  · refine (abs_real_inner_le_norm _ _).trans ?_
    rw [translate_norm]
    exact mul_le_mul_of_nonneg_right ((defect_norm hc hκ hq hs f hf j).trans
      (near hC hω hd hu')) (norm_nonneg _)
  push Not at hu'
  exact (h hc hκ I hs hε hj hh f hf hu hr hu'.1 hu'.2 g).trans
    (mul_le_mul_of_nonneg_right (far hC hd N j r) (norm_nonneg _))

theorem Screened.cutoff_bound (h : Screened ν η C ω) (hC : 0 ≤ C) (hω : 0 < ω)
    (hd : 0 < d) (hk : 1 ≤ k) (I : Interval ν hc κ ε L₀ T b a δ p q)
    (hε : ε ≤ η) (hj : j < T) (hh : Homogeneous (q j)) (hf : ∀ x, |f x| ≤ 1)
    (hu : u ∈ box (3*Tree.combine s m/4)) {w : ∀ r, Word A r → ℝ}
    (hw : Decays (q j) (2*k) d D w) :
    |⟪defect hc hκ hq hs f j,translate hh u (cutoff (q j) w (Tree.combine s m))⟫| ≤
      price C ω d N j m u * D := by
  rw [cutoff,map_sum,inner_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh' := hw.summable.sum_le_tsum (range (Tree.combine s m/16+1))
    fun _ _ => mul_nonneg (Real.exp_pos _).le lpNorm_nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hh'.trans hw.bound) (price_nonneg hC))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [← mul_assoc]
  exact (h.translated hc hκ hq hs hC hω hd I hε hj hh hf hu
    (Nat.lt_succ_iff.mp (mem_range.mp hr)) (w r)).trans
    (mul_le_mul_of_nonneg_left (layer_norm hk r)
      (mul_nonneg (price_nonneg hC) (Real.exp_pos _).le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict
end
