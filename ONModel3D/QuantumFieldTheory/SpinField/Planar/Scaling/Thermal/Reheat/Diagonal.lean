module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Zoom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Result

/-! Realizing a second limit by the original heated lattice states.
The apportionment of meshes is made after the continuum scale sequence
has been specified. All choices beyond the selected row thresholds
retain the same magnetic law and vanishing rescaled mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Infrared (zoom)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}

variable {η c C D : ℝ} {G : ℝ → ℝ} {s : ℕ → ℝ} {Y : FieldLaw 2}

theorem eventually_upper {ρ : ℕ → ProbabilityMeasure (SpinConfiguration 2)}
    {z : ℕ → Spacing → Spacing} {a : ℕ → Spacing} (hS : IsRawField S)
    (hl : HasFieldLimit atTop (fun i => law (ρ i) S (z i) (a i)) P)
    (hD : 0 < D) (hb : BoxBound ρ a z D) :
    ∀ᶠ i in atTop, Upper (law (ρ i) S (z i) (a i)) D := by
  filter_upwards [hb] with i hi
  refine upper_of_box (ρ := fun _ => ρ i) (z := fun _ => z i) (a := fun _ => a i)
    hS ⟨tendsto_const_nhds, ?_⟩ hD (Eventually.of_forall fun _ => hi)
  intro n f
  have he := (hl.2 n f).2.1 i
  exact ⟨he, fun _ => he, tendsto_const_nhds⟩

/-- One diagonal of length scales and actual lattice indices. The
unit axial reading uses the radius rounded on that very mesh. -/
structure Diagonal (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hs : ∀ i, 0 < s i) (G : ℝ → ℝ) (v : ℕ → ℕ) (Y : FieldLaw 2) : Prop where
  cofinal : Tendsto v atTop atTop
  band : ∀ i, temperature betaChi T (u (v i)) q ∈ Set.Icc (betaChi / 2) betaChi
  fine : Vanishing (fun i => zoomMesh (s i) (hs i) (reciprocal (u (v i)) (h.pos (v i))))
  mass : Tendsto (fun i => s i * rate betaChi T m (u (v i)) q) atTop (𝓝 0)
  unit : Tendsto (fun i => value ν S p T q (u (v i)) (h.pos (v i)) (s i) / G (s i))
    atTop (𝓝 1)
  field : HasFieldLimit atTop (fun i => zoom (h.lattice hS (v i)).field G (s i)) Y

theorem zoom_diagonal (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos G)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hp : ∀ r, 0 < r → 0 < G r)
    (hs : ∀ i, 0 < s i) (hy : Tendsto (zoom P G ∘ s) atTop (𝓝 Y)) :
    ∃ good : ℕ → ℕ → Prop, (∀ i, ∀ᶠ j in atTop, good i j) ∧
      ∀ v : ℕ → ℕ, (∀ i, good i (v i)) → Diagonal hS h hs G v Y := by
  let X (i j : ℕ) := zoom (h.lattice hS j).field G (s i)
  have he (i j : ℕ) : X i j = law (row T q (u j)) S
      (fun _ => zoomUnit (probeUnit ν S p (reciprocal (u j) (h.pos j))) (hp _ (hs i)))
      (zoomMesh _ (hs i) (reciprocal (u j) (h.pos j))) :=
    zoom_law _ hS _ _ (hs i) (hp _ (hs i))
  obtain ⟨D, hD, hb⟩ := zoom_bound h hT hq hz hl hg hη hc
  have hu (i) : ∀ᶠ j in atTop, Upper (X i j) D := by
    simp_rw [he]
    exact eventually_upper hS (zoom_limit hS h (hs i) (hp _ (hs i))) hD (hb _ (hs i) (hp _ (hs i)))
  have hw (i) : Tendsto (X i) atTop (𝓝 (zoom P G (s i))) :=
    (zoom_limit hS h (hs i) (hp _ (hs i))).1.congr fun j => (he i j).symm
  obtain ⟨ok, hok, hd⟩ := Upper.diagonal hu hw hy
  let ε (i : ℕ) := 1 / (i + 1 : ℝ)
  have he₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let good (i j : ℕ) := ok i j ∧ i ≤ j ∧ temperature betaChi T (u j) q ∈
    Set.Icc (betaChi / 2) betaChi ∧
    (zoomMesh _ (hs i) (reciprocal (u j) (h.pos j))).val ≤ ε i ∧
    |s i * rate betaChi T m (u j) q| ≤ ε i ∧
    dist (value ν S p T q (u j) (h.pos j) (s i) / G (s i)) 1 ≤ ε i
  refine ⟨good, fun i => ?_, fun v hv => ?_⟩
  · have hε : 0 < ε i := by unfold ε; positivity
    have ha := zoomMesh_vanishing (vanishing_reciprocal h.strict h.pos) (hs i)
    have hm := (hz.const_mul (s i)).abs
    rw [mul_zero, abs_zero] at hm
    have ht := (hl _ (hs i)).div_const (G (s i))
    rw [div_self (hp _ (hs i)).ne'] at ht
    exact (hok i).and ((eventually_ge_atTop i).and
      ((eventually_band hT hq h.strict.tendsto_atTop).and
        ((Tendsto.eventually_le_const hε ha).and ((hm.eventually_le_const hε).and
          ((tendsto_iff_dist_tendsto_zero.mp ht).eventually_le_const hε)))))
  · refine ⟨tendsto_atTop_mono (fun i => (hv i).2.1) tendsto_id,
      fun i => (hv i).2.2.1, ?_, ?_, ?_, hd v (fun i => (hv i).1)⟩
    · exact squeeze_zero (fun i => (zoomMesh _ (hs i) _).property.le)
        (fun i => (hv i).2.2.2.1) he₀
    · exact squeeze_zero_norm (fun i => (Real.norm_eq_abs _).trans_le (hv i).2.2.2.2.1) he₀
    · exact tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ => dist_nonneg) (fun i => (hv i).2.2.2.2.2) he₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
