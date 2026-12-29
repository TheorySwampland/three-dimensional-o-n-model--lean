module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Strong.Prolong

/-! Each polarized entry pairs a measured wall response with an ordinary
magnetic density. Only the density needs convergence in square mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response

open Filter MeasureTheory QFTInfra.Foundation Critical.Interaction
open Thermal.Dose.Leg (Magnetic)
open Thermal.Dose.Neutral.Dipole (vacuum)
open Angular.Lattice (Probe Angle)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ : ℝ} {n : ℕ}
    {ι : Type*} {l : Filter ι} {A : Data ι} {x : Magnetic K Δ}
    {D : Set (Point 2)} {F G : Probe → Config 2 n → Angle}
    {f g : Config 2 n → Magnetic K Δ}

structure Reading (l : Filter ι) (A : Data ι) (x : Magnetic K Δ)
    (D : Set (Point 2)) (F : Probe → Config 2 n → Angle) (f : Config 2 n → Magnetic K Δ) : Prop where
  mean : Strong l D (interior D) (fun i z => A.mean i (F (A.probe i) z)) (fun z => ⟪vacuum K Δ,f z⟫_ℝ)
  read : Probed l D (interior D) (fun i z => A.read i (F (A.probe i) z)) (fun z => ⟪x,f z⟫_ℝ)

theorem Source.reading (h : Source l A x) (hD : IsCompact D)
    (hU : ∀ z ∈ D, z ≠ 0 ∧ QFTInfra.Foundation.radius z < 1) (q : Fin n → Bool) :
    Reading l A x D (fun ξ => ξ.mode q) (point K Δ q) :=
  ⟨h.strong D hD hU q,h.probed D hD hU q⟩

theorem Reading.prolong (h : Reading l A x D F f) (m : ℕ) :
    Reading l A x D (fun ξ z => F ξ (fun j => z (Fin.castAdd m j)))
      (fun z => f (fun j => z (Fin.castAdd m j))) :=
  ⟨h.mean.prolong h.read.compact m,h.read.prolong m⟩

private theorem product [l.NeBot] {P Q : ι → Config 2 n → ℝ} {p q w : Config 2 n → ℝ}
    (hP : Probed l D (interior D) P p) (hQ : Strong l D (interior D) Q q)
    (hc : ContinuousOn w (safe (interior D) n)) (hw : Measurable w)
    {M : ℝ} (hb : ∀ᵐ z ∂domain D n, |w z| ≤ M)
    (hs : ∀ᵐ z ∂domain D n, z ∈ safe (interior D) n ∨ w z = 0) :
    Report l (domain D n) (fun i z => P i z * (w z * Q i z)) (fun z => p z * (w z * q z)) := by
  have h := hQ.weight hc hw hb
  obtain ⟨hi,hl⟩ := hP.pair h (hs.mono fun z hz => hz.imp_right fun h => by simp [h])
  exact ⟨hi,(hP.bounded.choose_spec.and h.eventual).mono fun _ hi => hi.1.1.integrable_mul hi.2,hl⟩

theorem Reading.pair [l.NeBot] (h : Source l A x) (hF : Reading l A x D F f)
    (hG : Reading l A x D G g) {w : Config 2 n → ℝ} (hw : Measurable w)
    (hc : ContinuousOn w (safe (interior D) n))
    {M : ℝ} (hb : ∀ᵐ z ∂domain D n, |w z| ≤ M)
    (hs : ∀ᵐ z ∂domain D n, z ∈ safe (interior D) n ∨ w z = 0) :
    Report l (domain D n)
      (fun i z => w z * A.pair i (Lattice.tensor (F (A.probe i) z) (G (A.probe i) z)))
      (fun z => w z * ⟪Double.wedge (vacuum K Δ) x,Double.simple (f z) (g z)⟫_ℝ) := by
  apply (((product hG.read hF.mean hc hw hb hs).sub
    (product hF.read hG.mean hc hw hb hs)).mul (Real.sqrt 2)⁻¹).congr
  · intro i z
    rw [h.split]
    ring
  · intro z
    rw [Double.wedge,real_inner_smul_left,inner_sub_left,Double.simple_inner,Double.simple_inner]
    ring

theorem Report.volume_of_support {P : ι → Config 2 n → ℝ} {p : Config 2 n → ℝ}
    (h : Report l (domain D n) P p) (hD : IsCompact D)
    (hP : ∀ i z, (∃ j, z j ∉ D) → P i z = 0) (hp : ∀ z, (∃ j, z j ∉ D) → p z = 0) :
    Report l volume P p := by
  let E : Set (Config 2 n) := Set.pi Set.univ (fun _ => D)
  have hE : MeasurableSet E := MeasurableSet.univ_pi fun _ => hD.measurableSet
  have he : domain D n = volume.restrict E := by
    change Measure.pi (fun _ : Fin n => volume.restrict D) = volume.restrict E
    rw [← Measure.restrict_pi_pi]
    rfl
  have hind {v : Config 2 n → ℝ} (hv : ∀ z, (∃ j, z j ∉ D) → v z = 0) :
      E.indicator v = v := by
    funext z
    by_cases hz : z ∈ E
    · exact Set.indicator_of_mem hz _
    rw [Set.indicator_of_notMem hz,hv]
    simpa [E,Set.mem_pi] using hz
  have hm {v : Config 2 n → ℝ} (hv : ∀ z, (∃ j, z j ∉ D) → v z = 0) :
      Integrable v (domain D n) ↔ Integrable v volume := by
    rw [he]
    change IntegrableOn v E ↔ Integrable v volume
    rw [← integrable_indicator_iff hE,hind hv]
  have hi {v : Config 2 n → ℝ} (hv : ∀ z, (∃ j, z j ∉ D) → v z = 0) :
      (∫ z, v z ∂domain D n) = ∫ z, v z := by
    rw [he,← integral_indicator hE,hind hv]
  refine ⟨(hm hp).mp h.integrable,h.eventual.mono fun i hi => (hm (hP i)).mp hi,?_⟩
  simpa only [hi hp,hi (hP _)] using h.limit

private theorem distinct (μ : Measure (Point 2)) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ z ∂Measure.pi (fun _ : Fin n => μ), Function.Injective z := by
  classical
  have ha : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 := by
    refine (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_fst continuous_snd).measurableSet).mpr ?_
    refine .of_forall fun z => ?_
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_eq_eq_singleton'] using measure_singleton (μ := μ) z
  have he (i j : Fin n) : ∀ᵐ z ∂Measure.pi (fun _ : Fin n => μ), z i = z j → i = j := by
    by_cases h : i = j
    · exact .of_forall fun _ _ => h
    have hm := Coordinates.split_preserving μ h
    have ht : ∀ᵐ p ∂(μ.prod μ).prod (Measure.pi fun _ : Coordinates.Others h => μ),
        p.1.1 ≠ p.1.2 :=
      Measure.quasiMeasurePreserving_fst.ae ha
    filter_upwards [hm.quasiMeasurePreserving.ae ht] with z hz
    rw [Coordinates.split_pair] at hz
    exact fun h' => (hz h').elim
  exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => he i j

theorem Reading.pair_volume [l.NeBot] (h : Source l A x) (hF : Reading l A x D F f)
    (hG : Reading l A x D G g) {w : Config 2 n → ℝ} (hw : Measurable w)
    (hc : ContinuousOn w (safe (interior D) n))
    {M : ℝ} (hb : ∀ z, |w z| ≤ M)
    (hs : ∀ z, (∃ j, z j ∉ interior D) → w z = 0) :
    Report l volume
      (fun i z => w z * A.pair i (Lattice.tensor (F (A.probe i) z) (G (A.probe i) z)))
      (fun z => w z * ⟪Double.wedge (vacuum K Δ) x,Double.simple (f z) (g z)⟫_ℝ) := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hF.read.compact.measure_lt_top.ne
  have hsafe : ∀ᵐ z ∂domain D n, z ∈ safe (interior D) n ∨ w z = 0 := by
    filter_upwards [distinct (n := n) (volume.restrict D)] with z hz
    by_cases hi : ∀ j, z j ∈ interior D
    · exact Or.inl ⟨hz,hi⟩
    exact Or.inr (hs _ (not_forall.mp hi))
  refine (hF.pair h hG hw hc (Eventually.of_forall hb) hsafe).volume_of_support hF.read.compact
    (fun _ z hz => ?_) (fun z hz => ?_) <;>
    rw [hs z (hz.imp fun j hj => fun hj' => hj (interior_subset hj')),zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
