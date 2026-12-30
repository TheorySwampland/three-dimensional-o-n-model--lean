module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Projection.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Reverse
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Pair

/-! The two-copy prediction energy of a regular neighborhood has its
magnetic limit. Shrinking the neighborhood recovers the energy of
the entire magnetic germ. -/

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
open Recovery.Separation.Transfer (Square)
open Recovery.Separation.Boundary (germ germ_le germ_eq)
open scoped Topology BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {U : Ultrafilter ℕ}
    {h : Realizes ν S p u Q} {K : Set (Point 2)} {hK : IsCompact K} {s : ℝ}
    {F : Field 2 →ᵇ ℝ}

def energy (Q : FieldLaw 2) (F : Field 2 →ᵇ ℝ) (m : MeasurableSpace (Field 2)) :=
  letI := instMeasurableSpaceField 2
  ∫ ω, (Q.toMeasure[F | m]) ω * (Q.toMeasure[F | m]) ω ∂Q.toMeasure

theorem energy_limit {ι Ξ : Type*} {l : Filter ι} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} {X : ι → Ξ → ℝ} {Y : Ξ → ℝ}
    (hx : ∀ i, MemLp (X i) 2 ρ) (hy : MemLp Y 2 ρ)
    (ht : Tendsto (fun i => ∫ ξ, (X i ξ - Y ξ)^2 ∂ρ) l (𝓝 0)) :
    Tendsto (fun i => ∫ ξ, X i ξ * X i ξ ∂ρ) l (𝓝 (∫ ξ, Y ξ * Y ξ ∂ρ)) := by
  refine Tendsto.mono_left (tendsto_of_seq_tendsto ?_) (tendsto_iff_comap.mp ht)
  intro n hn
  have hn' := tendsto_comap_iff.mp hn
  have he : Square ρ (X ∘ n) Y := ⟨hy,fun _ => hx _,hn'⟩
  simpa only [Measure.restrict_univ,Pi.mul_apply,Function.comp_def] using
    Separation.Boundary.integral_pair he he Set.univ

theorem Stable.replica_limit (hs : Stable hK ν (Window.mesh h) U s)
    (hu : (U : Filter ℕ) ≤ atTop) (hs' : 0 < s)
    (hd : volume (frontier (Metric.thickening s K)) = 0)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hf : ∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => replica (table h (Metric.thickening s K) n) (score h F n))
      (U : Filter ℕ) (𝓝 (energy Q F (Magnetic.info (Metric.thickening s K)))) := by
  obtain ⟨ρ,hρ,π,G,hπ,hl,hG,hg,ht⟩ := Block.Coupling.exists_coupling hS h.limit.1
  let D := Metric.thickening s K
  let X n := predictOld (table h D n) (score h F n)
  let Y := Q.toMeasure[F | Magnetic.info D]
  have hv (n) := valid h hS hf n
  have hx (n) : Valid (X n) := predictOld_valid _ (hv n)
  have hy : MemLp Y 2 Q.toMeasure :=
    (Joint.unit_memLp F.continuous.measurable hf).condExp one_le_two
  have hm : Measurable Y := stronglyMeasurable_condExp.measurable.mono (Magnetic.info_le D) le_rfl
  have hw : MeasurePreserving G ρ Q.toMeasure := ⟨hG,hg⟩
  have he := energy_limit (ρ := ρ) (X := fun n => X n ∘ π n) (Y := Y ∘ G)
    (fun n => Joint.unit_memLp ((hx n).1.comp (hπ n)) (fun _ => (hx n).2 _))
    (hy.comp_measurePreserving hw) (hs.coupled hu hs' hd hν hS hQ hπ hl hG hg ht hf)
  have hz : energy Q F (Magnetic.info D) = ∫ ξ, Y (G ξ) * Y (G ξ) ∂ρ := by
    change (∫ ω, Y ω * Y ω ∂Q.toMeasure) = _
    rw [← hg,integral_map (f := fun ω => Y ω * Y ω) hG.aemeasurable (hm.mul hm).aestronglyMeasurable]
  rw [show Metric.thickening s K = D from rfl,hz]
  refine he.congr fun n => ?_
  have hk : ρ.map (π n) = vacuum := (hl n).trans (congrArg ProbabilityMeasure.toMeasure
    (StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi))
  rw [replica_eq _ (hv n),← hk]
  exact (integral_map (hπ n).aemeasurable ((hx n).1.mul (hx n).1).aestronglyMeasurable).symm

theorem germ_limit {r : ℕ → ℝ} (hr : Antitone r) (hp : ∀ n, 0 < r n)
    (ht : Tendsto r atTop (𝓝 0)) (hf : ∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => energy Q F (Magnetic.info (Metric.thickening (r n) K))) atTop
      (𝓝 (energy Q F (germ K))) := by
  have hm : Antitone (fun n => Magnetic.info (Metric.thickening (r n) K)) :=
    fun _ _ h => Magnetic.info_mono (Metric.thickening_mono (hr h) _)
  have hx : MemLp F 2 Q.toMeasure := Joint.unit_memLp F.continuous.measurable hf
  rw [germ_eq K hp ht]
  exact energy_limit (X := fun n => Q.toMeasure[F | Magnetic.info (Metric.thickening (r n) K)])
    (fun _ => hx.condExp one_le_two) (hx.condExp one_le_two)
    (Separation.Boundary.Reverse.square hm (fun _ => Magnetic.info_le _) hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar
end
