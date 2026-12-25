module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Cluster
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Room
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Spread

/-! An observable whose readings do not depend on its scale factors out of a word, because at
an arbitrarily small scale it is uncorrelated with the word, item 7 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point corner norm_corner_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : List Piece} {p : Space} {r : ℝ} {n : ℕ}

theorem Free.far (h : Free p r W) : ∀ b ∈ W, ∀ x ∈ b.region, 3 * r < ‖x - p‖ := by
  obtain ⟨m,c,hc,hp,-⟩ := h
  intro b hb x hx
  obtain ⟨k,hk⟩ := hc.inside b hb
  have h1 := hk hx
  rw [mem_closedBall,dist_eq_norm] at h1
  have h2 := (hp k).dist
  have h3 := norm_sub_le_norm_sub_add_norm_sub p x (c k)
  rw [norm_sub_rev p x] at h3
  linarith

theorem exists_well_weight : ∃ B : ℝ, 0 < B ∧ ∀ (e : ℝ) (s : Bool) (L : ℕ) (p : Space), 0 < e →
    ∀ᶠ R : ℕ in atTop, ((Piece.well s L e p).atom R).weight ≤ B * e := by
  obtain ⟨K,hK,h1⟩ := exists_well_bound
  refine ⟨27 * (3 / 2) ^ 3 * K,by positivity,fun e s L p he => ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop
    (by positivity : 0 < 3 / 2 * e)).eventually_ge_atTop 1] with R hR
  refine (weight_ball (c := p) (r := 3 / 2 * e) (K := K / e ^ 2) (fun x hx => ?_)
    (fun x => h1 e he _) (by positivity) hR s).trans_eq (by field_simp)
  rw [mem_closedBall,dist_eq_norm]
  exact (well_region he p hx).2

/-- Pieces at the scale `e` are a shape. -/
theorem shape_pieces {a : Fin n → Piece} {w : Fin n → ℝ} {e : ℝ} (he : 0 < e)
    (hd : ∀ k l, k ≠ l → ∀ x ∈ (a k).region, ∀ y ∈ (a l).region, e ≤ ‖x - y‖)
    (hi : ∀ k, ∀ x ∈ (a k).region, ‖x - p‖ ≤ 6 * e)
    (hw : ∀ k, ∀ᶠ R : ℕ in atTop, ((a k).atom R).weight ≤ w k) :
    ∀ᶠ R : ℕ in atTop, Shape (fun k => (a k).isDouble) w (e / 4) R (fun k => (a k).atom R) ∧
      ∀ k, ∀ y ∈ ((a k).atom R).region, dist y (corner R p) ≤ 8 * e * R := by
  filter_upwards [eventually_all.mpr hw,tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 / e),
    eventually_ge_atTop 1] with R h1 h2 hR
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  refine ⟨⟨fun k => Piece.isDouble_atom _ _,h1,fun k l hkl => sites_dist he h2 (hd k l hkl)⟩,
    fun k y hy => ?_⟩
  obtain ⟨q,hq,h3⟩ := region_near hR hy
  rw [dist_eq_norm]
  refine site_norm hR ?_
  rw [Tensor.point_sub]
  have h4 := hi k q hq
  have h5 := norm_corner_le hR p
  have h6 : 4 / (R:ℝ) ≤ e / 2 := by
    rw [div_le_iff₀ hR']
    rw [div_le_iff₀ he] at h2
    linarith
  have h7 : (2:ℝ) / R + 2 / R = 4 / R := by ring
  calc ‖point R y - point R (corner R p)‖ = ‖(point R y - q) + (q - p) +
        -(point R (corner R p) - p)‖ := by
          congr 1
          abel
    _ ≤ ‖point R y - q‖ + ‖q - p‖ + ‖-(point R (corner R p) - p)‖ := norm_add₃_le
    _ ≤ 8 * e := by
        rw [norm_neg]
        linarith

/-- A reading which agrees with that of an observable at every small scale. -/
theorem factor (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hb : Bounded i j ν) (hn : Null i j ν) (hp : Positive i j ν)
    (hs : Slab i j ν) (hr0 : 0 < r) (hW : Clear W) (hW' : Free p r W) {P e₀ : ℝ} (hP : 0 ≤ P)
    (he₀ : 0 < e₀) (a : ℝ → Fin n → Piece) (w : ℝ → Fin n → ℝ) (v g : ℕ → ℝ)
    (hd : ∀ e, 0 < e → ∀ k l, k ≠ l → ∀ x ∈ (a e k).region, ∀ y ∈ (a e l).region, e ≤ ‖x - y‖)
    (hi : ∀ e, 0 < e → ∀ k, ∀ x ∈ (a e k).region, ‖x - p‖ ≤ 6 * e)
    (hw : ∀ e, 0 < e → ∀ k, 0 ≤ w e k ∧ ∀ᶠ R : ℕ in atTop, ((a e k).atom R).weight ≤ w e k)
    (hc : ∀ e, 0 < e → e ≤ e₀ → Shape.price (fun k => (a e k).isDouble) (w e) (e / 4) ≤ P)
    (hv : ∀ e, 0 < e → e ≤ e₀ →
      Tendsto (fun R => read i j ν (List.ofFn (a e)) R - v R) atTop (𝓝 0))
    (hg : ∀ e, 0 < e → e ≤ e₀ →
      Tendsto (fun R => g R - read i j ν (List.ofFn (a e) ++ W) R) atTop (𝓝 0)) :
    Tendsto (fun R => g R - v R * read i j ν W R) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  obtain ⟨M,hM⟩ := hb.read hW
  have hM' : 0 < max M 1 := by positivity
  obtain ⟨ω,hω,h1⟩ := cluster h hij hf hr hn hp hs n hr0 hW hW' hP (by positivity : 0 < η / 4)
  let e := min e₀ (ω / 8)
  have he : 0 < e := by positivity
  have he1 : e ≤ e₀ := min_le_left _ _
  have he2 : 8 * e ≤ ω := by linarith [min_le_right e₀ (ω / 8)]
  filter_upwards [hM,h1 (8 * e) (e / 4) _ (w e) (by positivity) (by linarith) he2
      (fun k => (hw e he k).1) (hc e he he1),
    shape_pieces he (hd e he) (hi e he) fun k => (hw e he k).2,
    Metric.tendsto_nhds.mp (hv e he he1) (η / (4 * max M 1)) (by positivity),
    Metric.tendsto_nhds.mp (hg e he he1) (η / 4) (by positivity)] with R g1 g2 g3 g4 g5
  have g6 := g2 _ g3.1 g3.2
  have g7 : List.ofFn (fun k => (a e k).atom R) = (List.ofFn (a e)).map (Piece.atom R) := by
    rw [List.map_ofFn]
    rfl
  rw [g7,← List.map_append] at g6
  change |read i j ν (List.ofFn (a e) ++ W) R - read i j ν (List.ofFn (a e)) R *
    read i j ν W R| ≤ η / 4 at g6
  rw [dist_zero_right,Real.norm_eq_abs] at g4 g5 ⊢
  have g8 : |(read i j ν (List.ofFn (a e)) R - v R) * read i j ν W R| ≤ η / 4 := by
    rw [abs_mul]
    refine (mul_le_mul g4.le (g1.trans (le_max_left _ 1)) (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  rw [abs_lt] at g5 ⊢
  rw [abs_le] at g6 g8
  constructor <;> nlinarith [g5.1,g5.2,g6.1,g6.2,g8.1,g8.2]

theorem mean_flip (R : ℕ) (A : List Atom) :
    mean i j ν R (A.map Atom.flip) = mean i j ν R A := by
  have h1 (σ : SpinConfiguration N) : value i j ν R (A.map Atom.flip) σ =
      conj (value i j ν R A σ) := by
    simp only [value,List.map_map,Function.comp_def,flip_value,map_list_prod]
  simp only [mean,h1,integral_conj,Complex.conj_re]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
