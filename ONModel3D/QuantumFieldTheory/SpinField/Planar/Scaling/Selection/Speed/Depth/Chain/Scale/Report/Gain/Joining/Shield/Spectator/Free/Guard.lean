module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Collect

/-! Every bounded observation on a separated region only sees the replacement. This gives a first-moment bound at the same wall as the high estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks Drawing)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent Converges sample)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

open Recovery.Strong.Exterior (Cylinder)
open Recovery.Strong.Magnetic (info local_lattice)
open Zoom (Guard response project views CylinderBound bounded_project)
variable {m : Mesh ν S p Q 1} {Y : Field 2 → ℝ} {μ : FieldLaw 2}
    {T : Table} {v : Field 2 → ℝ} {U : Set (Point 2)} {M N : ℝ}

theorem Clear.apart (hb : 0 < B) (h : Clear B x O) : Disjoint (region B x) O := by
  refine Set.disjoint_left.mpr fun y hy ho => ?_
  simp only [region,Set.mem_iUnion] at hy
  obtain ⟨i,_,hi⟩ := hy
  have hp : 0 < extent B x i := Table.extent_pos hb x i
  have hn := h i y ho
  rw [dist_eq_norm] at hn
  have ht := hn.trans (Current.Multiple.norm_le_radius _)
  exact (show QFTInfra.Foundation.radius (y-Diagram.center x (Diagram.first i)) < extent B x i
    from hi).not_ge ((le_mul_of_one_le_left hp.le (by norm_num : (1:ℝ) ≤ 4)).trans ht)

theorem Replaced.guarded (h : Replaced hν S p Q T U M) (hS : IsRawField S)
    (hO : Disjoint U O) (m : Mesh ν S p Q 1) :
    Guard ν S (axialUnit hν) m.spacing (m.read hν T) O M := by
  intro Y hY
  filter_upwards [h m] with i hi
  obtain ⟨W,hw,hb⟩ := hi
  let Z := project S (axialUnit hν) (m.spacing i) Y
  have hz : IsBoundedObservable Z := bounded_project hS _ _ hY
  have he := (local_lattice hS (axialUnit hν) (m.spacing i) hY.2.1).mono
    (show Recovery.location (m.spacing i) ⁻¹' O ⊆ (position (m.spacing i) ⁻¹' U)ᶜ from
      fun _ ho hu => Set.disjoint_left.mp hO hu ho)
  rw [response,hw.equal Z hz he,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((hw.right.mul hz).integrable ν).abs ((hz.integrable ν).abs.const_mul _) fun σ => ?_)
  change |W σ * Z σ| ≤ M * |Z σ|
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hb σ) (abs_nonneg _)

theorem Replaced.total_bound (h : Replaced hν S p Q T U M) (m : Mesh ν S p Q 1)
    (ht : Tendsto (fun j => ∫ σ, m.read hν T j σ ∂ν.toMeasure) atTop (𝓝 N)) :
    |N| ≤ M := by
  refine le_of_tendsto ht.abs ?_
  filter_upwards [h m] with i hi
  obtain ⟨W,hw,hb⟩ := hi
  rw [hw.integral]
  refine abs_integral_le_integral_abs.trans ?_
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono (hw.right.integrable ν).abs (integrable_const (μ := ν.toMeasure) M) hb

theorem Replaced.uniform (h : Replaced hν S p Q T U M) (hS : IsRawField S)
    (hO : Disjoint U O) (m : Mesh ν S p Q 1) (Y : Sight O) :
    ∃ K, ∀ i, |response ν S (axialUnit hν) m.spacing (m.read hν T) Y.val i| ≤ K := by
  have hh : ∀ᶠ i in atTop, |response ν S (axialUnit hν) m.spacing (m.read hν T) Y.val i| ≤ M := by
    filter_upwards [h.guarded hS hO m Y.val Y.property.1,h m] with i hi hi'
    obtain ⟨W,_,hb⟩ := hi'
    have hn := (abs_nonneg _).trans (hb (Stress.Fixed.exterior 0))
    refine hi.trans (mul_le_of_le_one_right hn ?_)
    have hp := bounded_project hS (axialUnit hν) (m.spacing i) Y.property.1
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (hp.integrable ν).abs (integrable_const (μ := ν.toMeasure) (1:ℝ))
        (fun _ => Y.property.2 _)
  obtain ⟨n,hn⟩ := eventually_atTop.1 hh
  let f i := |response ν S (axialUnit hν) m.spacing (m.read hν T) Y.val i|
  refine ⟨max M (∑ i ∈ range n, f i),fun i => ?_⟩
  rcases le_or_gt n i with hi|hi
  · exact (hn i hi).trans (le_max_left _ _)
  exact (single_le_sum (f := f) (fun _ _ => abs_nonneg _) (mem_range.mpr hi)).trans (le_max_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
