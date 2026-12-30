module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Reading.Localize

/-! Every weak magnetic projection of a bounded reading near a
compact set is seen in each open neighborhood. In particular an
angular reading which already has a magnetic limit can be realized
there by fixed local magnetic decisions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open Wall (vacuum)
open Wall.Separation (Window Decision Annulus)
open Wall.Separation.Patch
open QFTInfra.Foundation Recovery
open Recovery.Block.Joint (unit_memLp)
open Recovery.Smooth
open scoped Topology BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {U : Ultrafilter ℕ}
    {h : Realizes ν S p u Q} {K V : Set (Point 2)} {hK : IsCompact K} {s t : ℝ}
    {ι Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {l : Filter ι} {j : ι → ℕ}
    {D : ι → Set Site} {X : ι → Reading} {y : Field 2 → ℝ}
    {F : Field 2 →ᵇ ℝ}
open Recovery.Strong

theorem Stable.exposure (hs : Stable hK ν (Window.mesh h) U s)
    (hu : (U : Filter ℕ) ≤ atTop) (hs' : 0 < s)
    (hd : volume (frontier (Metric.thickening s K)) = 0)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hv : Metric.thickening s K ⊆ V) :
    Exposure h U id (table h (Metric.thickening s K)) V := by
  intro F hf δ hδ
  obtain ⟨τ,hτ,ψ,T,hψ,hl,hT,hg,ht⟩ := Block.Coupling.exists_coupling hS h.limit.1
  have r : Sample h τ ψ T :=
    ⟨fun n => ⟨hψ n,hl n⟩,⟨hT,hg⟩,fun _ => (lattice_scaled hS (probeUnit ν S p) _).1,ht⟩
  let D := Metric.thickening s K
  let Y := Q.toMeasure[F | Magnetic.info D]
  let y := fun ω => max 0 (min 1 (Y ω))
  have hy : Measurable[Magnetic.info D] y :=
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hr : Seen Q V y :=
    ⟨_,hy.mono ((Magnetic.info_mono hv).trans (Magnetic.le_exterior V)) le_rfl,.rfl⟩
  have hb (ω) : y ω ∈ Set.Icc (0:ℝ) 1 := ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  have hk : Y =ᵐ[τ.map T] y := by
    rw [hg]
    filter_upwards [Block.Joint.conditional_mem (ρ := Q.toMeasure)
      F.continuous.measurable hf (Magnetic.info_le D)] with ω hw
    exact (show Y ω = max 0 (min 1 (Y ω)) by rw [min_eq_right hw.2,max_eq_right hw.1])
  let X n := predictOld (table h D n) (score h F n)
  have hx : Reads τ ψ T (U : Filter ℕ) id X y := by
    refine (hs.coupled hu hs' hd hν hS hQ hψ hl hT hg ht hf).congr fun n =>
      integral_congr_ae ?_
    exact (ae_of_ae_map hT.aemeasurable hk).mono fun ξ hξ =>
      congrArg (fun x => (X n (ψ n ξ) - x)^2) hξ
  exact hx.approx r hν hS (tendsto_id.mono_left hu)
    (fun _ => predictOld_valid _ (valid h hS hf _)) (hy.mono (Magnetic.info_le _) le_rfl) hb hr hδ

variable {W : Ultrafilter ι}

theorem Near.regional (hd : Near h W j K D) (hK : IsCompact K)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (hj : Tendsto j (W : Filter ι) atTop)
    (ho : IsOpen V) (hv : K ⊆ V) : Regional h W j D V := by
  obtain ⟨ε,hε,he⟩ := hK.exists_thickening_subset_open ho hv
  have hu : (W.map j : Filter ℕ) ≤ atTop := hj
  have hp : Tendsto j (W : Filter ι) (W.map j : Filter ℕ) := tendsto_map
  have ha : Vanishing (Window.mesh h) := vanishing_reciprocal h.strict h.pos
  obtain ⟨s,⟨hn,hw⟩,hs,hs'⟩ :=
    (volume.dense_of_ae (stable hK hν ha hu)).exists_between hε
  have ht := hw.exposure hu hs hn hν hS hQ ((Metric.thickening_mono hs'.le _).trans he)
  have hr : Exposure h W j (table h (Metric.thickening s K) ∘ j) V := by
    intro F hf δ hδ
    obtain ⟨f,hf⟩ := ht F hf _ hδ
    exact ⟨f,hp.eventually hf⟩
  intro X hx hX y hy
  exact hr.regional hν hS hj X hx ((hX.and (hd _ hs)).mono fun _ hi => hi.1.mono hi.2) y hy

theorem Near.strong {R : ι → Set Site} (hd : Near h W j K D) (hK : IsCompact K)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (hj : Tendsto j (W : Filter ι) atTop)
    (ho : IsOpen V) (hv : K ⊆ V) (ha : ∀ x ∈ V, t/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*t)
    (hr : ∀ᶠ i in (W : Filter ι), table h V (j i) ⊆ R i)
    (r : Sample h ρ π G) (he : Reads ρ π G W j X y)
    (hx : ∀ i, Valid (X i)) (hX : ∀ᶠ i in (W : Filter ι), DependsOn (X i) (D i))
    (hy : Measurable y) (hb : ∀ ω, y ω ∈ Set.Icc (0:ℝ) 1) : Strong h W j t R X :=
  he.strong r hν hS hj hx hy hb (hd.regional hK hν hS hQ hj ho hv X hx hX y
    (he.projects r hν hS hj hx hy hb)) ha hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar
end
