module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Pair
import Mathlib.Tactic.Positivity

/-! Extend the bounded magnetic test theorem to a fixed exterior
block, keeping both the reader and the word table variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection

open Filter Finset MeasureTheory Critical Stress QFTInfra.Foundation
open Critical.Interaction (Kernel)
open Stress.Geometry
open Stress.Multiple.Expansion.Window (Block Word Valid kelvin kelvin_acts)
open Stress.Shear.Net.Window (mass Atom)
open Stress.Insertion.Radial (state)
open Spherical (Data Hall CompactBound)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ d C ε : ℝ}
    {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}

open Reference
open Letter.Packet.Field (mean mean_measurable abs_mean_le)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet.Sensor (Approaches step)
open scoped BoundedContinuousFunction

variable {A : Type} [Fintype A] {m n : ℕ} {L : Channel (width m) A}
    {U W : Reader A} {V : I → Reader A} {P : I → FieldLaw 2}
    {G : I → Reference.Source}

def Tests (l : Filter I) (P : I → FieldLaw 2) (V : I → Reader A)
    (Q : FieldLaw 2) (W : Reader A) : Prop :=
  ∀ {n : ℕ} {g : I → Recovery.Letter.Word A n → ℝ} {f : Recovery.Letter.Word A n → ℝ},
    Tendsto g l (𝓝 f) → ∀ b : Block,
      Tendsto (fun i => ∫ ω, mean (V i) n (g i) ω * b.value ω ∂(P i).toMeasure) l
        (𝓝 (∫ ω, mean W n f ω * b.value ω ∂Q.toMeasure))

theorem tests (h : Packet.Restart.Approx l P δ L U V)
    (hc : ∀ᶠ i in l, ConformalLaw (P i) (δ i))
    (hw : Approaches Q (fun n => (step Δ L)^[n] U) W)
    (s : Data Q K Δ) (hu : Meet.Restart.Regular U)
    (hP : Tendsto P l (𝓝 Q)) (hd : Tendsto δ l (𝓝 Δ))
    (hG : ∀ᶠ i in l, Reference.Generates (G i) (P i))
    (hp : Spherical.PowerBound l G) : Tests l P V Q W := by
  intro n g f hf b
  let B := ∑ z, |f z|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ht : Tendsto (fun i => ∑ z, |g i z|) l (𝓝 B) :=
    tendsto_finsetSum _ fun z _ => (tendsto_pi_nhds.mp hf z).abs
  refine unclip b s.products hG hp (mean_measurable W n f)
    (fun i => mean_measurable (V i) n (g i)) (add_nonneg hB zero_le_one)
    (fun ω => (abs_mean_le W n f ω).trans (le_add_of_nonneg_right zero_le_one)) ?_
    (Packet.Restart.pair h hc hw s.covariance hu hP hd hf)
  filter_upwards [ht.eventually_le_const (lt_add_one B)] with i hi ω
  exact (abs_mean_le _ _ _ _).trans hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection
end
