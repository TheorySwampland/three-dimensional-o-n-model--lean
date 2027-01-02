module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Subchart.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Match.Make
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Reality
import Mathlib.Tactic.Linarith

/-! The fixed edge estimate on all quarter pairs. Here the
subspace is the whole Hilbert space. Restriction to the magnetic
subspace is reserved for estimates across different meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Subchart

open Set Metric
open Refined.Cell (tile algebra pack index Resolves Fine)
open Refined.Transverse (Circles)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {A V E T : Set ℂ} {r b u : ℝ} {j : Finset ι} {S : Finset (Finset ι)}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {f : Finset (Finset ι) → ℝ}

open Refined.Cell (envelope)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)

variable {L : VonNeumannAlgebra H} {a : H}
    {h : Cyclic L Ω} {v : Cyclic L.commutant Ω} {U : Motion H}

structure Frame (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (u b : ℝ)
    (D : ι → Set ℂ) (E T : Set ℂ) (L : VonNeumannAlgebra H) : Prop extends Display M Ω u b D where
  disk : Resolves (envelope u) D E
  belt : Resolves (envelope u) D T
  margin : Margin E T b
  detect : Read.Dyadic.Detects M Ω
  inside : M T ≤ L
  room : ∀ y ∈ T, M (ball y (2*(b/8))) ≤ L

namespace Frame

variable [TopologicalSpace.SeparableSpace H] (w : Frame M Ω u b D E T L)
include w

theorem measure (hx : ‖x‖ = 1) (hp : Quarter.Pairs h v x a 1) :
    ∃ f, Window.Measurement M x Ω u b E T D f := by
  obtain ⟨f,hf,hf'⟩ := Match.make w.chart w.bounded (Circles.ball 0 (Cell.chart_pos w.ratio))
    w.circles w.belt (by linarith only [w.step] : 0 < b/8) w.tiles w.detect w.room w.inside hx hp
  exact ⟨f,⟨w.chart,w.ratio,w.step,w.small,w.fine,w.radial,w.disk,w.belt,w.margin,hf,hf'⟩,
    w.circles,w.tiles⟩

theorem fixed (h : Cyclic L Ω) (v : Cyclic L.commutant Ω)
    (hf : U Ω = Ω) (hl : conjugate U L = L) (hm : ∀ E, conjugate U (M E) = M E) :
    ∃ C : ℝ, 0 ≤ C ∧ Signal.Estimate h v U ⊤ (Survey.value M Ω u b E T D) C := by
  have hv : Quarter.Pairs h v Ω Ω 1 := fun Y hy => by
    rw [Complex.ofReal_one,one_mul]
    exact Quarter.vacuum_pair h v hy
  obtain ⟨_,k⟩ := w.measure w.bounded.vacuum.unit hv
  obtain ⟨C,hC,hh⟩ := Signal.fixed h v hf hl hm w.detect w.inside w.room k
  refine ⟨C,hC,?_⟩
  intro β inst x z c hp hx _
  choose f ht using fun i => w.measure (hx i) (hp i)
  simp_rw [fun i => Survey.eq (ht i)]
  exact hh c hp hx f ht

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Subchart
end
