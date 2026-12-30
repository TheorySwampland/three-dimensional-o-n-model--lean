module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Diagonal

/-! Choose the lattice rows before selecting a growing sequence of physical observations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram Reheat
open Infrared (zoom)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
    {η c C : ℝ} {G : ℝ → ℝ} {s : ℕ → ℝ}

theorem select_rows (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos G)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hp : ∀ r, 0 < r → 0 < G r) (hs : ∀ i, 0 < s i) :
    ∃ good : ℕ → ℕ → Prop, (∀ i, ∀ᶠ j in atTop, good i j) ∧
      ∀ a v : ℕ → ℕ, Tendsto a atTop atTop → (∀ i, good (a i) (v i)) →
      ∀ Y, Tendsto (zoom P G ∘ (s ∘ a)) atTop (𝓝 Y) →
        Diagonal hS h (s := s ∘ a) (fun i => hs (a i)) G v Y := by
  let X (i j : ℕ) := zoom (h.lattice hS j).field G (s i)
  have he (i j : ℕ) : X i j = law (row T q (u j)) S
      (fun _ => zoomUnit (probeUnit ν S p (reciprocal (u j) (h.pos j))) (hp _ (hs i)))
      (zoomMesh _ (hs i) (reciprocal (u j) (h.pos j))) :=
    zoom_law _ hS _ _ (hs i) (hp _ (hs i))
  obtain ⟨D,hD,hb⟩ := zoom_bound h hT hq hz hl hg hη hc
  have hu (i) : ∀ᶠ j in atTop, Upper (X i j) D := by
    simp_rw [he]
    exact eventually_upper hS (zoom_limit hS h (hs i) (hp _ (hs i))) hD (hb _ (hs i) (hp _ (hs i)))
  have hw (i) : Tendsto (X i) atTop (𝓝 (zoom P G (s i))) :=
    (zoom_limit hS h (hs i) (hp _ (hs i))).1.congr fun j => (he i j).symm
  obtain ⟨ok,hok,hd⟩ := select_fields hu hw
  let ε (i : ℕ) := 1 / (i + 1 : ℝ)
  have he₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let good (i j : ℕ) := ok i j ∧ i ≤ j ∧ temperature betaChi T (u j) q ∈
    Set.Icc (betaChi / 2) betaChi ∧
    (zoomMesh _ (hs i) (reciprocal (u j) (h.pos j))).val ≤ ε i ∧
    |s i * rate betaChi T m (u j) q| ≤ ε i ∧
    dist (value ν S p T q (u j) (h.pos j) (s i) / G (s i)) 1 ≤ ε i
  refine ⟨good,fun i => ?_, fun a v ha hv Y hy => ?_⟩
  · have hε : 0 < ε i := by unfold ε; positivity
    have ha := zoomMesh_vanishing (vanishing_reciprocal h.strict h.pos) (hs i)
    have hm := (hz.const_mul (s i)).abs
    rw [mul_zero,abs_zero] at hm
    have ht := (hl _ (hs i)).div_const (G (s i))
    rw [div_self (hp _ (hs i)).ne'] at ht
    exact (hok i).and ((eventually_ge_atTop i).and
      ((eventually_band hT hq h.strict.tendsto_atTop).and
        ((Tendsto.eventually_le_const hε ha).and ((hm.eventually_le_const hε).and
          ((tendsto_iff_dist_tendsto_zero.mp ht).eventually_le_const hε)))))
  refine ⟨tendsto_atTop_mono (fun i => (hv i).2.1) ha, fun i => (hv i).2.2.1,
    ?_, ?_, ?_, hd a v ha (fun i => (hv i).1) Y hy⟩
  · exact squeeze_zero (fun i => (zoomMesh _ (hs (a i)) _).property.le)
      (fun i => (hv i).2.2.2.1) (he₀.comp ha)
  · exact squeeze_zero_norm (fun i => (Real.norm_eq_abs _).trans_le (hv i).2.2.2.2.1) (he₀.comp ha)
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (hv i).2.2.2.2.2) (he₀.comp ha))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR
