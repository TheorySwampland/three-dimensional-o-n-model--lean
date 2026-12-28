module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Row

/-! Zero-mass realizations in unit axial normalization. Each
realization may choose its own field multiplier. The limiting law
and its normalization must hold on the same lattice meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Length (Band input)
open Infrared (zoom)

/-- Lattice realization of a magnetic law. The temperature stays
fixed when reading different distances in the same row. -/
structure Realization (S : LatticeFamily) (b : ℕ → Band) (a z : ℕ → Spacing)
    (P : FieldLaw 2) : Prop where
  fine : Vanishing a
  mass : Tendsto (fun i => (a i).val⁻¹ * m (b i)) atTop (𝓝 0)
  unit : Tendsto (fun i => (z i).val ^ 2 * axial (XY.freeState (b i)) (meshRadius (a i)))
    atTop (𝓝 1)
  field : HasFieldLimit atTop (fun i => law (XY.freeState (b i)) S (fun _ => z i) (a i)) P

def family (S : LatticeFamily) : Set (FieldLaw 2) :=
  {Y | ∃ (b : ℕ → Band) (a z : ℕ → Spacing), Realization S b a z Y}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}

variable {η c C : ℝ} {G : ℝ → ℝ} {s : ℕ → ℝ} {Y : FieldLaw 2}
  {hS : IsRawField S} {h : HeatedLimit ν S p T q u Q P}
  {hs : ∀ i, 0 < s i} {v : ℕ → ℕ}

theorem Diagonal.realization (d : Diagonal hS h hs G v Y)
    (hp : ∀ r, 0 < r → 0 < G r) :
    Realization S (fun i => ⟨_, d.band i⟩)
      (fun i => zoomMesh (s i) (hs i) (reciprocal (u (v i)) (h.pos (v i))))
      (fun i => zoomUnit (probeUnit ν S p (reciprocal (u (v i)) (h.pos (v i)))) (hp _ (hs i))) Y := by
  refine ⟨d.fine, d.mass.congr fun i => ?_, d.unit.congr' ?_, ?_⟩
  · simp only [zoomMesh, Dilation.mesh, reciprocal, mul_inv, inv_inv, rate, mul_assoc]
  · filter_upwards [Tendsto.eventually_le_const zero_lt_one d.fine] with i hi
    rw [meshRadius_eq_floor hi, zoomUnit_sq, value, row]
    simp only [zoomMesh, Dilation.mesh, reciprocal, mul_inv, inv_inv]
    rw [div_mul_eq_mul_div]
  · have he (i) := (zoom_law (row T q (u (v i))) hS (probeUnit ν S p)
      (reciprocal (u (v i)) (h.pos (v i))) (hs i) (hp _ (hs i))).symm
    change HasFieldLimit atTop (fun i => law (row T q (u (v i))) S
      (fun _ => zoomUnit (probeUnit ν S p (reciprocal (u (v i)) (h.pos (v i)))) (hp _ (hs i)))
      (zoomMesh (s i) (hs i) (reciprocal (u (v i)) (h.pos (v i))))) Y
    simp_rw [he]
    exact d.field

/-- No rate restriction on the continuum magnifications is required.
The new lattice row can also be chosen to satisfy any further finite
list of eventual conditions for that fixed physical observation. -/
theorem mem_family (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos G) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hp : ∀ r, 0 < r → 0 < G r)
    (hs : ∀ i, 0 < s i) (hy : Tendsto (zoom P G ∘ s) atTop (𝓝 Y)) : Y ∈ family S := by
  obtain ⟨good, hg', hd⟩ := zoom_diagonal hS h hT hq hz hl hg hη hc hp hs hy
  choose v hv using fun i => (hg' i).exists
  exact ⟨_, _, _, (hd v hv).realization hp⟩

theorem Orbit.cluster_subset (ho : Orbit P G η) (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos G) (hg : Growth η c C) (hc : 0 < c) :
    Infrared.cluster P G ⊆ family S := by
  intro Y hY
  obtain ⟨s, _, hY'⟩ := ho.realize hY
  exact mem_family hS h hT hq hz hl hg ho.strict.gap hc ho.strict.positive
    (s := Real.exp ∘ s) (fun _ => Real.exp_pos _) hY'.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
