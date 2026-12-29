module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.CoupledScore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Exposure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Moving.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Filter.Record

/-! Projection onto full moving angular records is magnetic. In
particular one bounded moving rectangle or a complete unbounded
exterior can be used at every lattice spacing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction
open QFTInfra.Foundation Recovery
open Recovery.Strong Recovery.Block

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {V : Set (Point 2)}
  {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
  {π : ℕ → Ξ → Spin} {G : Ξ → Field 2} {F : Field 2 →ᵇ ℝ}

open Block.Unit (Moving)

theorem Exposure.family {I : Type} [Fintype I] {A : ℕ → I → Set Site}
    {E : I → Set (Point 2)} (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hj : Tendsto j l atTop)
    (ha : ∀ k, Moving (E k) (Window.mesh h) (fun n => A n k))
    (hd : Pairwise fun k g => Disjoint (closure (E k)) (closure (E g)))
    (hv : (⋃ k, E k) ⊆ V) :
    Exposure h l j (fun i => ⋃ k, A (j i) k) V := by
  intro F hf δ hδ
  obtain ⟨τ,hτ,ψ,T,hψ,hu,hT,he,ht⟩ := Block.Coupling.exists_coupling hS h.limit.1
  let D := ⋃ k, E k
  let B (n : ℕ) := ⋃ k, A n k
  let Y := Q.toMeasure[F | Magnetic.info D]
  let Z (n) := fun σ => F (Window.normalized h n σ)
  let X n := predictOld (B n) (Z n)
  have hz n : Valid (Z n) :=
    ⟨F.continuous.measurable.comp ((lattice_scaled hS (probeUnit ν S p)) _).1,fun _ => hf _⟩
  have hi (n) : MemLp (Z n) 2 ν.toMeasure := Joint.unit_memLp (hz n).1 (hz n).2
  have hj' : MemLp F 2 Q.toMeasure := Joint.unit_memLp F.continuous.measurable hf
  have hp : Tendsto (fun n => ∫ ξ, (X n (ψ n ξ) - Y (T ξ))^2 ∂τ) atTop (𝓝 0) := by
    have hn := Block.Unit.Moving.strong hν hS (vanishing_reciprocal h.strict h.pos)
      h.limit.1 hQ hψ hu hT he ht ha hd hj' hi (coupled_score h hν hS hψ hu hT he ht F)
    refine hn.congr fun n => integral_congr_ae ?_
    have hx : ν.toMeasure = vacuum := congrArg ProbabilityMeasure.toMeasure
      (StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi)
    have hz' : (ν.toMeasure[Z n | ⨆ k, Cell.information (A n k)]) =ᵐ[τ.map (ψ n)] X n := by
      rw [hu,hx,Union.information,Cell.information_eq]
      exact predictOld_eq _ (hz n)
    filter_upwards [ae_of_ae_map (hψ n).aemeasurable hz'] with ξ hξ
    exact congrArg (fun x => (x - Y (T ξ))^2) hξ
  let y := fun ω => max 0 (min 1 (Y ω))
  have hy : Measurable[Magnetic.info D] y :=
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hr : Seen Q V y :=
    ⟨y,hy.mono ((Magnetic.info_mono hv).trans (Magnetic.le_exterior V)) le_rfl,.rfl⟩
  have hb (ω) : y ω ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  have hk : Y =ᵐ[τ.map T] y := by
    rw [he]
    filter_upwards [Joint.conditional_mem (ρ := Q.toMeasure)
      F.continuous.measurable hf (Magnetic.info_le D)] with ω hw
    exact (show Y ω = max 0 (min 1 (Y ω)) by rw [min_eq_right hw.2,max_eq_right hw.1])
  obtain ⟨g,hg⟩ := exposure_score h hν hS hψ hu hT he ht
    (fun n => predictOld_valid (B n) (hz n)) hr (hy.mono (Magnetic.info_le _) le_rfl) hb
    (hp.congr fun n => integral_congr_ae ((ae_of_ae_map hT.aemeasurable hk).mono
      fun ξ hξ => congrArg (fun a => (X n (ψ n ξ) - a)^2) hξ)) hδ
  exact ⟨g,hj.eventually hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
