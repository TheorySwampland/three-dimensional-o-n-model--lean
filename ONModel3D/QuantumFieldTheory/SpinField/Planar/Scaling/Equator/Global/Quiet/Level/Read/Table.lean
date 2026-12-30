module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Latitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Small
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm

/-! A fixed mesh needs a local bound for each of its individual
entries. The bounds can depend on the source and on the mesh, and
are imposed only almost everywhere in the latitude patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set StatisticalMechanics
open Loop (patch Weight)
open Loop.Ratio (radius)
open Loop.Time
open Physical (poleValue increment)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {η : ℝ × ℝ → ℝ}

theorem weighted (hw : Weight η) (hη : tsupport η ⊆ patch) {f : ℝ × ℝ → ℝ}
    (hm : Measurable fun z : patch => f z)
    {C : ℝ} (hb : ∀ᵐ z : ℝ × ℝ, z ∈ patch → |f z| ≤ C) :
    Integrable fun z => η z * f z := by
  have he (z : ℝ × ℝ) (hz : z ∉ patch) : η z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hz (hη h)
  have h : Measurable fun z => η z * f z := by
    have hp : MeasurableSet patch := measurableSet_Ioo.prod measurableSet_Ioo
    apply measurable_of_restrict_of_restrict_compl hp
    · exact (hw.smooth.continuous.measurable.comp measurable_subtypeVal).mul hm
    have hz : (patchᶜ).domRestrict (fun z => η z * f z) = fun _ => 0 := by
      funext z
      rw [Set.domRestrict_apply,he z z.property,zero_mul]
    rw [hz]
    exact measurable_const
  refine ((hw.smooth.continuous.integrable_of_hasCompactSupport hw.compact).norm.mul_const C).mono'
    h.aestronglyMeasurable ?_
  filter_upwards [hb] with z hz
  by_cases hp : z ∈ patch
  · rw [norm_mul,Real.norm_eq_abs (f z)]
    exact mul_le_mul_of_nonneg_left (hz hp) (norm_nonneg _)
  simp [he z hp]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ξ : H} {M : Set ℂ → VonNeumannAlgebra H} {n : ℕ}

/-- Bounds before angular averaging on one mesh. -/
structure TableBound (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (n : ℕ) : Prop where
  pole : ∃ C : ℝ, ∀ᵐ z : ℝ × ℝ, z ∈ patch → |poleValue ξ (placed M (orbit z)) (radius z)| ≤ C
  cost : ∀ k, 0 < k → k + 2 ≤ 12*n → ∃ C : ℝ, ∀ᵐ z : ℝ × ℝ, z ∈ patch →
    slot ξ (placed M (orbit z)) n k (radius z) ≤ ENNReal.ofReal C

theorem TableBound.finite (h : TableBound ξ M n) :
    ∀ᵐ z : ℝ × ℝ, z ∈ patch → ∀ k, 0 < k → k + 2 ≤ 12*n →
      slot ξ (placed M (orbit z)) n k (radius z) ≠ ⊤ := by
  have ht (k : ℕ) : ∀ᵐ z : ℝ × ℝ, z ∈ patch → 0 < k → k+2 ≤ 12*n →
      slot ξ (placed M (orbit z)) n k (radius z) ≠ ⊤ := by
    by_cases hk : 0 < k ∧ k+2 ≤ 12*n
    · obtain ⟨_,hb⟩ := h.cost k hk.1 hk.2
      exact hb.mono fun _ hz hp _ _ => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hz hp)
    exact .of_forall fun _ _ h₁ h₂ => (hk ⟨h₁,h₂⟩).elim
  exact (ae_all_iff.mpr ht).mono fun _ hz hp k => hz k hp

theorem TableBound.readable [TopologicalSpace.SeparableSpace H] (h : TableBound ξ M n)
    (hξ : ‖ξ‖ = 1) (hM : Seamless M) (hw : Weight η) (hη : tsupport η ⊆ patch) :
    Readable ξ M η n := by
  obtain ⟨_,hp⟩ := h.pole
  refine ⟨h.finite,?_⟩
  simp only [Quiet.field,reading_mul]
  refine integrable_reading (weighted hw hη (measurable_pole hξ hM) hp) fun k hk ht => ?_
  obtain ⟨C,hb⟩ := h.cost k hk ht
  refine weighted hw hη (C := (ENNReal.ofReal C).toReal)
    (measurable_slot hξ hM n k).ennreal_toReal ?_
  filter_upwards [hb] with z hz hp'
  rw [increment_eq,abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hz hp')

def BoundedTable (G : Ground H) (x : ℝ → H) (_ : ℝ → ℝ) (_ : ℝ) : Prop :=
  ∀ᶠ T in atTop, ∀ n : ℕ, 0 < n → TableBound (x T) (planeNet G.net) n

theorem reads_of_bound {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Weight η) (hη : tsupport η ⊆ patch) (hb : OnSource hν hS hp P BoundedTable) :
    OnSource hν hS hp P (Reads η) := by
  intro hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r ha G K hD hR
  have hb' := hb hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r K hD hR
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hz hu hW ht
    (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hz hu hW ht fun n => Real.exp_neg (t n)
  unfold BoundedTable at hb'
  unfold Reads
  exact .of_forall fun _ => hb'.mono fun _ hT j _ =>
    (hT _ (pow_pos two_pos j)).readable (Sphere.vector_norm ..) ⟨q.planar,q.circles⟩ hw hη

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read
end
