module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Projection.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.MovingExposure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Replica
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Pairing

/-! Prediction of a fixed magnetic score from all the true angles
in a regular neighborhood, on the original coupling. The width
was selected before choosing the score. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open Wall (vacuum)
open Wall.Separation (Window)
open Wall.Separation.Patch
open QFTInfra.Foundation Recovery
open Recovery.Strong Recovery.Block
open scoped Topology BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {U : Ultrafilter ℕ} {a : ℕ → Spacing}
    {h : Realizes ν S p u Q} {K : Set (Point 2)} {hK : IsCompact K} {s : ℝ}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {F : Field 2 →ᵇ ℝ}

theorem Stable.tendsto (hs : Stable hK ν a U s) (hu : (U : Filter ℕ) ≤ atTop)
    {Z : ℕ → ℝ} {z : ℝ} (hg : ∀ n, Tendsto n atTop atTop →
      Stable hK ν (a ∘ n) atTop s → Tendsto (Z ∘ n) atTop (𝓝 z)) :
    Tendsto Z (U : Filter ℕ) (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra he
  let E := {i | ¬ dist (Z i) z < ε}
  have hE : (U : Filter ℕ) ≤ 𝓟 E := le_principal_iff.mpr (Ultrafilter.eventually_not.mpr he)
  obtain ⟨n,hn,hg'⟩ := hs.select (le_inf hu hE)
  obtain ⟨i,h₁,h₂⟩ := ((tendsto_principal.mp (hn.mono_right inf_le_right)).and
    (Metric.tendsto_nhds.mp (hg n (hn.mono_right inf_le_left) hg') _ hε)).exists
  exact h₁ h₂

def table (h : Realizes ν S p u Q) (D : Set (Point 2)) (n : ℕ) :=
  location (Window.mesh h n) ⁻¹' D

def score (h : Realizes ν S p u Q) (F : Field 2 →ᵇ ℝ) (n : ℕ) : Reading :=
  fun σ => F (Window.normalized h n σ)

theorem valid (h : Realizes ν S p u Q) (hS : IsRawField S)
    (hf : ∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) (n : ℕ) : Valid (score h F n) :=
  ⟨F.continuous.measurable.comp ((lattice_scaled hS (probeUnit ν S p)) _).1,fun _ => hf _⟩

theorem Stable.coupled (hs : Stable hK ν (Window.mesh h) U s)
    (hu : (U : Filter ℕ) ≤ atTop) (hs' : 0 < s)
    (hd : volume (frontier (Metric.thickening s K)) = 0)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = Q.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => Window.normalized h n (π n ξ) f) atTop (fun ξ => G ξ f))
    (hf : ∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => ∫ ξ, (predictOld (table h (Metric.thickening s K) n) (score h F n)
      (π n ξ) - (Q.toMeasure[F | Magnetic.info (Metric.thickening s K)]) (G ξ))^2 ∂ρ)
      (U : Filter ℕ) (𝓝 0) := by
  let D := Metric.thickening s K
  let Y := Q.toMeasure[F | Magnetic.info D]
  have hv := valid h hS hf
  have hi (n) : MemLp (score h F n) 2 ν.toMeasure := Joint.unit_memLp (hv n).1 (hv n).2
  have hj : MemLp F 2 Q.toMeasure := Joint.unit_memLp F.continuous.measurable hf
  have he : ν.toMeasure = vacuum := congrArg ProbabilityMeasure.toMeasure
    (StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi)
  have ha : Vanishing (Window.mesh h) := vanishing_reciprocal h.strict h.pos
  refine hs.tendsto hu fun n hn hn' => ?_
  have hw := hn'.strong hν hS (ha.comp hn) (h.limit.1.comp hn) hQ hs'
    (π := π ∘ n) (fun i => hp (n i)) (fun i => hl (n i)) hG hg
    (fun f => (ht f).comp hn) hd hj (fun i => hi (n i))
    ((coupled_score h hν hS hp hl hG hg ht F).comp hn)
  refine hw.congr fun i => integral_congr_ae ?_
  have hx : ν.toMeasure[score h F (n i) | Cell.information (table h D (n i))]
      =ᵐ[ρ.map (π (n i))] predictOld (table h D (n i)) (score h F (n i)) := by
    rw [hl,he,Cell.information_eq]
    exact predictOld_eq _ (hv _)
  exact (ae_of_ae_map (hp _).aemeasurable hx).mono fun ξ hξ =>
    congrArg (fun x => (x - Y (G ξ))^2) hξ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar
end
