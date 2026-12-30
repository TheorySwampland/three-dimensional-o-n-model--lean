module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Transfer.Cost
import Mathlib.Tactic.Linarith
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Wall.Paired

/-! Pass an arbitrary prescribed quadratic comparison factor to the
joint field limit. Only the additive lattice error is discarded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Transfer

open Reference MeasureTheory Filter Critical NonGaussian Stress
open Meet.Restart (Tight Regular boxUnit box_factor)
open Meet.Restart.Tagged
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry
open QFTInfra.Foundation UniqueCFT.Report
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {μ : FieldLaw 2}
    {A : Type} [Fintype A] {P Q : Reader A}

open StatisticalMechanics
open Recovery.Layer.Band (Tree)
open Recovery.Layer.Band.Tree (combine)
open Meet.Restart (sensor)

open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Transfer (Windowed loss continuous_loss loss_le)
open Selection.Letter.Packet.Sensor (step)

variable {Δ θ : ℝ} {m : ℕ} {c : Spacing} {p : RealTest} {K : Channel (width m) A}

theorem limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (Meet.Restart.joint hν S p μ c).NeBot)
    (hK : Meet.Mixing.Interior K) (hP : Windowed P) (hQ : Windowed Q)
    (hb : ∀ η > (0:ℝ), ∀ᶠ L in Meet.Restart.joint hν S p μ c,
      let P' := sensor hP.tight hS (boxUnit hν) L
      let Q' := sensor hQ.tight hS (boxUnit hν) L
      let H := Meet.Terminal.rule hK
      (∫ σ, ((Tree.one P' m H).output.distance (Tree.one Q' m H).output 0 σ)^2 ∂ν.toMeasure) ≤
        (∫ σ, (P'.distance Q' 0 σ)^2 ∂ν.toMeasure) * θ + η) :
    let W := (μ.map fun ω => c.val • ω).toMeasure
    (∫ ω, loss (step Δ K P) (step Δ K Q) ω ∂W) ≤
      (∫ ω, loss P Q ω ∂W) * θ := by
  let U := step Δ K P
  let V := step Δ K Q
  let F (ω : Field 2) (b : ℝ) := loss U V (b • ω)
  have hu := regular_step Δ K hP.regular
  have hv := regular_step Δ K hQ.regular
  have hf : Continuous (Function.uncurry F) :=
    (continuous_loss hu hv).comp (continuous_snd.smul continuous_fst)
  have hB (ω b) : ‖F ω b‖ ≤ 4 := loss_le U V _
  have ht := field_limit hν hS hp hμ hΔ hc m 1
  let W := μ.map fun ω => c.val • ω
  let B := (∫ ω, loss P Q ω ∂W.toMeasure) * θ
  let G := BoundedContinuousFunction.ofNormedAddCommGroup (loss P Q)
    (continuous_loss hP.regular hQ.regular) 4 (loss_le P Q)
  have hi := Sphere.Wall.sampled (D := id) hν hS (visits hν hS hp hμ hΔ hc m 0).1.1 G
  have he : (∫ ω, F ω 1 ∂W.toMeasure) ≤ B := by
    refine minimum ht (factor_limit hν hS hp hμ hΔ hc m 1) hf hB fun η hη => ?_
    have hj : Tendsto (fun L => (∫ σ, G (Sphere.sample ν S L σ) ∂ν.toMeasure) * θ)
        (Meet.Restart.joint hν S p μ c) (𝓝 B) := hi.mul_const _
    filter_upwards [hb (η/2) (half_pos hη),hj.eventually_le_const
      (show B < B + η/2 from lt_add_of_pos_right _ (half_pos hη))] with L hL hL'
    let s := Sphere.sample ν S (combine m L)
    have hs : Measurable s := (continuous_const_smul _).measurable.comp (hS _).1
    have hg : Continuous fun ω => F ω (factor ν Δ m 1 L) :=
      (continuous_loss hu hv).comp (continuous_const_smul _)
    simp only [Function.iterate_one]
    rw [ProbabilityMeasure.toMeasure_map,integral_map hs.aemeasurable hg.aestronglyMeasurable]
    have he (T : Reader A) (hT : Tight T) (σ : Ω) :
        (Tree.one (sensor hT hS (boxUnit hν) L) m (Meet.Terminal.rule hK)).output.read σ 0 =
          (step Δ K T).law (factor ν Δ m 1 L • s σ) := by
      simpa only [Function.iterate_one,adjusted,Nat.zero_add] using! iterate hK hν hS hT Δ 0 L σ
    refine le_trans ?_ (show B + η/2 + η/2 ≤ B + η by linarith)
    refine le_trans ?_ (add_le_add_left hL' (η/2))
    simp only [Recovery.Letter.Sensor.distance,he] at hL
    simp only [F,loss,U,V]
    simp only [Meet.Restart.sensor,box_factor,Letter.Packet.Field.origin] at hL
    exact hL
  simpa only [F,one_smul] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Transfer
end
