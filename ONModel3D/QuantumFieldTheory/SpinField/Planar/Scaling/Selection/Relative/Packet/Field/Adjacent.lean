module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Return

/-! Transfer the adjacent comparison on a single original lattice
sample to the difference of the two conditional probabilities on
a single field. The two depths have the same terminal box size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory NonGaussian Filter Stress Critical
open Meet.Restart (boxUnit Regular Tight distance distance_integrable)
open Recovery.Layer.Band
open Recovery.Layer.Match.Sphere (sample)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2} {c : Spacing} {Δ : ℝ}
    {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A} {U : Reader A}

def report (hc : Meet.Mixing.Interior K) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hu : Tight U) (n L : ℕ) :=
  (Tree.iterate (Meet.Terminal.rule hc) (Meet.Restart.sensor hu hS (boxUnit hν) L) n).output

theorem adjacent (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hl : (Meet.Restart.joint hν S p μ c).NeBot)
    (hc : Meet.Mixing.Interior K) (hu : Tight U) (hr : Regular U)
    (n : ℕ) (a : A) (B : ℝ)
    (h : ∀ ε > (0:ℝ), ∀ᶠ L in Meet.Restart.joint hν S p μ c,
      (∫ σ, distance (report hc hν hS hu (n+1) L)
        (report hc hν hS hu n (Tree.combine m L)) 0 σ ∂ν.toMeasure) ≤ B + ε) :
    (∫ ω, |(((Sensor.step Δ K)^[n+2] U).law ω).mass a -
      (((Sensor.step Δ K)^[n+1] U).law ω).mass a|
      ∂(μ.map (fun ω => c.val • ω)).toMeasure) ≤ B := by
  let s := fun L => sample ν S ((Tree.combine m)^[n+2] L)
  have hs (L) : Measurable (s L) := (continuous_const_smul _).measurable.comp (hS _).1
  have h₂ := (factor_limit hν hS hp hμ hΔ hl m (n+1)).comp
    (Meet.Restart.Tagged.revisit hν hS hp hμ hΔ hl m 1)
  refine compare (regular_iterate Δ K hr (n+2)) (regular_iterate Δ K hr (n+1)) a hs
    (field_limit hν hS hp hμ hΔ hl m (n+2)) (factor_limit hν hS hp hμ hΔ hl m (n+2))
    h₂ (fun ε hε => ?_)
  filter_upwards [h ε hε] with L hL
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (distance_integrable ν _ _ 0) (.of_forall fun σ => ?_)).trans hL
  let X := report hc hν hS hu (n+1) L
  let Y := report hc hν hS hu n (Tree.combine m L)
  have hv := Finset.single_le_sum
    (f := fun b => |(X.read σ 0).mass b - (Y.read σ 0).mass b|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  refine le_trans ?_ hv
  unfold X Y report
  rw [iterate hc hν hS hu Δ,iterate hc hν hS hu Δ]
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
