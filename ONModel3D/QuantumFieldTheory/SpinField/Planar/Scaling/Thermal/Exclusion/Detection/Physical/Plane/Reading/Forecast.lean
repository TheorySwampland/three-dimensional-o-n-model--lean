module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Reading.Regional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Discard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Complete

/-! Predict bounded continuous field tests on an angular table.
Coupled convergence of these predictions puts them on an annular
record. The resulting approximation survives another projection. -/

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
variable {R : ι → Set Site} {W : Ultrafilter ι}

def Forecast (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (t : ℝ)
    (D R : ι → Set Site) : Prop :=
  ∀ F : Field 2 →ᵇ ℝ, (∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) → Strong h l j t R
    (fun i => predictOld (D i) (score h F (j i)))

theorem Forecast.recovers (hr : Forecast h l j t D R) : Recovers h l j t D R :=
  fun F => hr F.test (fun _ => F.bound _)

theorem Near.forecast (hd : Near h W j K D) (hK : IsCompact K)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (hj : Tendsto j (W : Filter ι) atTop)
    (ho : IsOpen V) (hv : K ⊆ V) (ha : ∀ x ∈ V, t/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*t)
    (hr : ∀ᶠ i in (W : Filter ι), table h V (j i) ⊆ R i)
    (r : Sample h ρ π G)
    (he : ∀ F : Field 2 →ᵇ ℝ, (∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) →
      ∃ y, Measurable y ∧ (∀ ω, y ω ∈ Set.Icc (0:ℝ) 1) ∧
        Reads ρ π G W j (fun i => predictOld (D i) (score h F (j i))) y) :
    Forecast h W j t D R := by
  intro F hf
  obtain ⟨y,hy,hb,hy'⟩ := he F hf
  exact hd.strong hK hν hS hQ hj ho hv ha hr r hy'
    (fun _ => predictOld_valid _ (valid h hS hf _)) (.of_forall fun _ => predictOld_on ..)
    hy hb

theorem Forecast.predicts (hr : Forecast h l j t D R)
    (r : Sample h ρ π G) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j l atTop) (hx : ∀ i, Valid (X i)) (hy : Measurable y)
    (hb : ∀ ω, y ω ∈ Set.Icc (0:ℝ) 1) (he : Reads ρ π G l j X y) :
    Strong h l j t R (fun i => predictOld (D i) (X i)) := by
  intro ε hε
  have hs : Seen Q Set.univ y :=
    ⟨_,(full_info hy).mono (Recovery.Strong.Magnetic.le_exterior _) le_rfl,.rfl⟩
  obtain ⟨f,hf⟩ := he.approx r hν hS hj hx hy hb hs (half_pos hε)
  have hv (ω) : exteriorTest f ω ∈ Set.Icc (0:ℝ) 1 := f.bound _
  obtain ⟨F,hF⟩ := hr _ hv _ (half_pos hε)
  refine ⟨F,?_⟩
  filter_upwards [hf,hF] with i hi hi'
  have hw := valid h hS hv (j i)
  have hh := (predict_contraction (D i) (hx i) hw).trans_lt hi
  exact ⟨hi'.1,(triangle (predictOld_valid _ (hx i)) (predictOld_valid _ hw)
    (lattice_valid h hS F (j i))).trans_lt ((add_lt_add hh hi'.2).trans_eq (add_halves ε))⟩

theorem sample_of_field (r : Sample h ρ π G) (hS : IsRawField S) (hy : Measurable y)
    (hb : ∀ ω, y ω ∈ Set.Icc (0:ℝ) 1) (hj : Tendsto j l atTop) :
    ∃ Y : ι → Reading, (∀ i, Valid (Y i)) ∧ Reads ρ π G l j Y y := by
  obtain ⟨Z,hz,hw,ht⟩ := Block.Joint.approximate hS (a := Window.mesh h)
    (z := probeUnit ν S p) (fun n => (r.mesh n).measurable) r.field.measurable
    r.field.map_eq r.limit (full_info hy) hb
  exact ⟨Z ∘ j,fun i => ⟨(hz _).mono (Cell.information_le _) le_rfl,hw (j i)⟩,
    (show Tendsto _ atTop _ from ht).comp hj⟩

theorem sample_of_angular (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j (W : Filter ι) atTop) (hx : ∀ i, Valid (X i)) :
    ∃ y, ProjectsField h W j X y := by
  let Z := fun a : Bool => if a then X else fun i σ => 1-X i σ
  have hz (a i) : Valid (Z a i) := by
    cases a
    · refine ⟨measurable_const.sub (hx i).1,fun σ => ?_⟩
      exact ⟨sub_nonneg.mpr ((hx i).2 σ).2,sub_le_self _ ((hx i).2 σ).1⟩
    exact hx i
  obtain ⟨y,_,he⟩ := project_whole h hν hS hj hz (by intro i σ; simp [Z])
  exact ⟨_,he true⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar
end
