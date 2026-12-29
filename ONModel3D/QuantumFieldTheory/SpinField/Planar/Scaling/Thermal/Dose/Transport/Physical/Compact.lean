module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Contraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The radial contraction is compact. A state of bounded energy is close
to the vacuum on a small disk, so its conjugate is a bounded local
operator on finitely many fixed vectors. Heat of such vectors is compact. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Diamond.Domain UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting
open Filter Set Complex
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [InnerProductSpace ℂ E] in
/-- Uniform approximation by convergent families gives convergence. -/
theorem converges_of_near {ι : Type*} (W : Ultrafilter ι) [CompleteSpace E] {f : ι → E}
    (h : ∀ η > (0:ℝ), ∃ g : ι → E, (∀ i, ‖f i - g i‖ ≤ η) ∧ ∃ y, Tendsto g W (𝓝 y)) :
    ∃ y, Tendsto f W (𝓝 y) := by
  refine cauchy_iff_exists_le_nhds.mp (Metric.cauchy_iff.mpr ⟨inferInstance, fun η hη => ?_⟩)
  obtain ⟨g, hg, y, hy⟩ := h (η / 4) (by positivity)
  have hs := Metric.tendsto_nhds.mp hy (η / 4) (by positivity)
  refine ⟨_, image_mem_map hs, ?_⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  have h₁ : dist (g i) (g j) < η / 4 + η / 4 :=
    (dist_triangle_right _ _ y).trans_lt (add_lt_add hi hj)
  have h₂ : dist (f i) (g i) ≤ η / 4 := (dist_eq_norm _ _).trans_le (hg i)
  have h₃ : dist (g j) (f j) ≤ η / 4 := by rw [dist_comm, dist_eq_norm]; exact hg j
  have := dist_triangle4 (f i) (g i) (g j) (f j)
  linarith

variable [CompleteSpace E] {U : OneParameterUnitaryGroup E} {S : Heat U} {Ω : E}
    {J : Conjugation E} {l : Flow (Motion E)} {p : ℝ → E →L[ℂ] E} {M : ℝ → VonNeumannAlgebra E}

/-- Concentric disks with a split between any two of them, where a positive
time brings every bounded energy close to the vacuum on a small disk. -/
structure Disks (G : Tube S 1) (Ω : E) (J : Conjugation E) (l : Flow (Motion E))
    (p : ℝ → E →L[ℂ] E) (M : ℝ → VonNeumannAlgebra E) : Prop where
  unit : ‖Ω‖ = 1
  vacuum : ∀ t, l t Ω = Ω
  heat : ∀ t x, S.T t x = p t x
  dilate : ∀ t r, 0 < r → conjugate (l t) (M r) = M (Real.exp t * r)
  mirror : J.image (M 1) = (M 1).commutant
  cyclic : ∀ r, 0 < r → DenseRange fun A : M r => (A.val : E →L[ℂ] E) Ω
  split : ∀ r s, 0 < r → r < s → ∃ e : E ≃ₗᵢ[ℂ] Product E,
    ∀ X ∈ M r, ∀ Y ∈ (M s).commutant, ∀ x, e (X (Y x)) = rep X Y (e x)
  carry : ∀ r, 0 < r → ∃ s, r < s ∧ ∃ d R : ℝ, 0 < d ∧ 0 < R ∧
    Carries G Ω (M r) (M s).commutant d R
  fade : ∀ η > (0:ℝ), ∃ r, 0 < r ∧ ∀ X ∈ M r, ∀ x y,
    ‖⟪p 1 x, X (p 1 y)⟫_ℂ - ⟪Ω, X Ω⟫_ℂ * ⟪p 1 x, p 1 y⟫_ℂ‖ ≤ η * ‖X‖ * ‖x‖ * ‖y‖

namespace Disks

variable {G : Tube S 1} (D : Disks G Ω J l p M) (h : Heats J l p)
include D h

/-- The conjugation of the unit disk exchanges a disk with the exterior of
the inverse disk. -/
theorem inverse {r : ℝ} (hr : 0 < r) : J.image (M r).commutant = M r⁻¹ := by
  have hi : J.image (M 1).commutant = M 1 := by rw [← D.mirror, J.image_twice]
  have h₁ : M r = conjugate (l (Real.log r)) (M 1) := by
    rw [D.dilate _ _ one_pos, mul_one, Real.exp_log hr]
  have h₂ : M r⁻¹ = conjugate (l (-Real.log r)) (M 1) := by
    rw [D.dilate _ _ one_pos, mul_one, Real.exp_neg, Real.exp_log hr]
  have hj (y : E) : J.act (l (Real.log r) y) = l (-Real.log r) (J.act y) := by
    rw [← h.flip, J.twice]
  rw [h₁, UniqueCFT.Geometry.Wedge.conjugate_commutant, h₂]
  conv_rhs => rw [← hi]
  apply VonNeumannAlgebra.ext
  intro A
  rw [J.mem_image, UniqueCFT.Geometry.Wedge.mem_conjugate, UniqueCFT.Geometry.Wedge.mem_conjugate,
    J.mem_image]
  refine iff_of_eq (congrArg (· ∈ (M 1).commutant) (ContinuousLinearMap.ext fun x => ?_))
  change (l (Real.log r)).symm (J.act (A (J.act (l (Real.log r) x)))) =
    J.act ((l (-Real.log r)).symm (A (l (-Real.log r) (J.act x))))
  have hs (t : ℝ) (y : E) : (l t).symm y = l (-t) y := by rw [l.neg]; rfl
  rw [hs, hs, neg_neg, hj, hj]

/-- Closeness to the vacuum at an arbitrary positive time. -/
theorem fade_time {q η : ℝ} (hq : 0 < q) (hη : 0 < η) : ∃ r, 0 < r ∧ ∀ X ∈ M r, ∀ x y,
    ‖⟪p q x, X (p q y)⟫_ℂ - ⟪Ω, X Ω⟫_ℂ * ⟪p q x, p q y⟫_ℂ‖ ≤ η * ‖X‖ * ‖x‖ * ‖y‖ := by
  obtain ⟨r, hr, hf⟩ := D.fade η hη
  have he := Real.exp_log hq
  let v := l (Real.log q)
  refine ⟨q * r, by positivity, fun X hX x y => ?_⟩
  rw [← he, ← D.dilate _ _ hr] at hX
  have hh := hf _ (UniqueCFT.Geometry.Wedge.mem_conjugate.mp hX) (v.symm x) (v.symm y)
  have hp (z : E) : v (p 1 (v.symm z)) = p q z := by
    rw [h.scale _ _ zero_le_one, he, mul_one, v.apply_symm_apply]
  have ha (z : E) : v.conjStarAlgEquiv.symm X z = v.symm (X (v z)) := rfl
  have hv : v Ω = Ω := D.vacuum _
  have hi (a b : E) : ⟪a, v.conjStarAlgEquiv.symm X b⟫_ℂ = ⟪v a, X (v b)⟫_ℂ := by
    rw [ha, ← v.inner_map_map, v.apply_symm_apply]
  have hn : ‖v.conjStarAlgEquiv.symm X‖ ≤ ‖X‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => by
      rw [ha, v.symm.norm_map]
      exact (X.le_opNorm _).trans_eq (by rw [v.norm_map])
  change ‖⟪_, v.conjStarAlgEquiv.symm X _⟫_ℂ - ⟪Ω, v.conjStarAlgEquiv.symm X Ω⟫_ℂ * _‖ ≤
    η * ‖v.conjStarAlgEquiv.symm X‖ * _ * _ at hh
  rw [hi, hi, hp, hp, hv, ← v.inner_map_map (p 1 _), hp, hp, v.symm.norm_map, v.symm.norm_map] at hh
  exact hh.trans (by gcongr)

/-- Heat of a bounded local orbit of any fixed vector converges. -/
theorem vector_converges {ι : Type*} (W : Ultrafilter ι) {r : ℝ} (hr : 0 < r)
    {X : ι → E →L[ℂ] E} (hX : ∀ i, X i ∈ M r) {C : ℝ} (hn : ∀ i, ‖X i‖ ≤ C) (f : E)
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ y, Tendsto (fun i => p (u / 2) (X i f)) W (𝓝 y) := by
  obtain ⟨s, hs, d, R, hd, hR, hc⟩ := D.carry r hr
  obtain ⟨e, he⟩ := D.split r s hr hs
  have hsym : ∀ t, 0 ≤ t → ∀ x y, ⟪x, S.T t y⟫_ℂ = ⟪S.T t x, y⟫_ℂ := fun t ht x y => by
    rw [D.heat, D.heat, h.symmetric t ht]
  refine converges_of_near W fun η hη => ?_
  obtain ⟨_, ⟨Y, rfl⟩, hY⟩ := Metric.mem_closure_iff.mp (D.cyclic r hr f)
    (η / (|C| + 1)) (by positivity)
  obtain ⟨y, hy⟩ := heat_converges G e he hsym hd hR hc W (X := fun i => X i * Y.val)
    (fun i => mul_mem (hX i) Y.property) (C := |C| * ‖Y.val‖)
    (fun i => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((hn i).trans (le_abs_self C))
      (norm_nonneg _))) hu hu'
  refine ⟨fun i => p (u / 2) (X i (Y.val Ω)), fun i => ?_, y, ?_⟩
  · rw [← map_sub, ← map_sub]
    refine (h.contract _ (by positivity) _).trans (((X i).le_opNorm _).trans ?_)
    rw [dist_eq_norm] at hY
    refine (mul_le_mul ((hn i).trans (le_abs_self C)) hY.le (norm_nonneg _) (abs_nonneg C)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  · simpa only [D.heat, mul_apply_eq_comp] using hy

/-- Heat of the radial contraction converges on bounded families. -/
theorem heat_radial {ι : Type*} (W : Ultrafilter ι) {x : ι → E} (hx : ∀ i, ‖x i‖ ≤ 1)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ y, Tendsto (fun i => p (u / 2) (radial J l p r (x i))) W (𝓝 y) := by
  have hq : 0 < (1 - r) / (1 + r) := div_pos (by linarith [hr.2]) (by linarith [hr.1])
  have hr' : r ∈ Ioc (0:ℝ) 1 := ⟨hr.1, hr.2.le⟩
  let v (i : ι) := radial J l p r (x i)
  have hv (i : ι) : ‖J.act (v i)‖ ≤ 1 := by
    rw [J.act.norm_map]
    exact (h.radial_contract hr' _).trans (hx i)
  choose y hy using fun i => show ∃ y, ‖y‖ ≤ 1 ∧ J.act (v i) = p ((1 - r) / (1 + r)) y from
    ⟨_, by
      rw [(l _).norm_map, J.push_apply, J.act.norm_map]
      exact (h.contract _ hq.le _).trans (by rw [J.act.norm_map, J.act.norm_map]; exact hx i),
      (h.radial_mirror hr' (x i)).trans (h.radial_swap hr' (J.act (x i))).symm⟩
  refine converges_of_near W fun η hη => ?_
  obtain ⟨s, hs, hf⟩ := D.fade_time h hq (η := η ^ 2 / 4) (by positivity)
  obtain ⟨e, he⟩ := D.split (s / 2) s (half_pos hs) (half_lt_self hs)
  obtain ⟨Q, n, f, hQ, hQs, hQq, hQn, hQc, hz⟩ := split_approximation e D.unit
    (η := η / 2) (half_pos hη)
  have hQm : Q ∈ M s := by
    rw [← (M s).commutant_commutant]
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun Y hY => (hQc Y ⟨Y, fun z => ?_⟩).symm
    simpa only [one_apply_eq_self] using he 1 (one_mem _) Y hY z
  choose Z hZ hZn using fun i => hz (J.act (v i))
  have hZm (i : ι) (k : Fin n) : J.push (Z i k) ∈ M (s / 2)⁻¹ := by
    rw [← D.inverse h (half_pos hs)]
    refine J.push_mem_image (VonNeumannAlgebra.mem_commutant_iff.mpr fun X hX => ?_)
    refine ((hZn i k).2 X ⟨X, fun z => ?_⟩).symm
    simpa only [one_apply_eq_self] using he X hX 1 (one_mem _) z
  have hc (k : Fin n) := D.vector_converges h W (inv_pos.mpr (half_pos hs)) (fun i => hZm i k)
    (C := 1) (fun i => J.push_norm_le _ |>.trans ((hZn i k).1.trans (hv i))) (J.act (f k)) hu hu'
  choose c hc using hc
  refine ⟨fun i => ∑ k, p (u / 2) (J.push (Z i k) (J.act (f k))), fun i => ?_, ∑ k, c k,
    tendsto_finsetSum _ fun k _ => hc k⟩
  have hw : ∑ k, p (u / 2) (J.push (Z i k) (J.act (f k))) = p (u / 2) (J.act (Q (J.act (v i)))) := by
    rw [hZ, map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [J.push_apply, J.twice]
  change ‖p (u / 2) (v i) - ∑ k, p (u / 2) (J.push (Z i k) (J.act (f k)))‖ ≤ η
  rw [hw, ← map_sub]
  refine (h.contract _ (by positivity) _).trans ?_
  change ‖v i - J.act (Q (J.act (v i)))‖ ≤ η
  rw [← J.act.norm_map, map_sub, J.twice]
  let w := J.act (v i)
  change ‖w - Q w‖ ≤ η
  have hQi (a b : E) : ⟪Q a, b⟫_ℂ = ⟪a, Q b⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint] at hQs
    rw [← ContinuousLinearMap.adjoint_inner_right, hQs]
  have hQe (a : E) : Q (Q a) = Q a := DFunLike.congr_fun hQq a
  have hsq (a : E) : (‖a - Q a‖ : ℂ) ^ 2 = ⟪a, (1 - Q) a⟫_ℂ := by
    have h₀ := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (a - Q a)
    change _ = (‖a - Q a‖ : ℂ) ^ 2 at h₀
    rw [← h₀, inner_sub_left, hQi, map_sub, hQe, sub_self, inner_zero_right, sub_zero]
    rfl
  have hb := hf (1 - Q) (sub_mem (one_mem _) hQm) (y i) (y i)
  rw [← (hy i).2, ← hsq, ← hsq] at hb
  have h₁ : ‖1 - Q‖ ≤ 2 := (norm_sub_le _ _).trans (by
    have := ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E)
    change ‖(1 : E →L[ℂ] E)‖ ≤ 1 at this
    linarith)
  have h₂ : ‖(‖Ω - Q Ω‖ : ℂ) ^ 2 * ⟪w, w⟫_ℂ‖ ≤ η ^ 2 / 4 := by
    rw [norm_mul, norm_pow, Complex.norm_real, norm_norm]
    have h₃ : ‖⟪w, w⟫_ℂ‖ ≤ 1 := (norm_inner_le_norm _ _).trans
      ((mul_le_mul (hv i) (hv i) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    have h₄ : ‖Ω - Q Ω‖ ^ 2 ≤ (η / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hQn 2
    calc
      _ ≤ (η / 2) ^ 2 * 1 := mul_le_mul h₄ h₃ (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h₅ : η ^ 2 / 4 * ‖1 - Q‖ * ‖y i‖ * ‖y i‖ ≤ η ^ 2 / 2 := by
    have := (hy i).1
    calc
      _ ≤ η ^ 2 / 4 * 2 * 1 * 1 := by gcongr
      _ = _ := by ring
  have h₆ : ‖(‖w - Q w‖ : ℂ) ^ 2‖ ≤ η ^ 2 := by
    calc
      _ = ‖((‖w - Q w‖ : ℂ) ^ 2 - (‖Ω - Q Ω‖ : ℂ) ^ 2 * ⟪w, w⟫_ℂ) +
          (‖Ω - Q Ω‖ : ℂ) ^ 2 * ⟪w, w⟫_ℂ‖ := by rw [sub_add_cancel]
      _ ≤ η ^ 2 / 2 + η ^ 2 / 4 := (norm_add_le _ _).trans (add_le_add (hb.trans h₅) h₂)
      _ ≤ _ := by nlinarith [sq_nonneg η]
  rw [norm_pow, Complex.norm_real, norm_norm] at h₆
  exact (sq_le_sq₀ (norm_nonneg _) hη.le).mp h₆

/-- The radial contraction is a compact operator. -/
theorem compact {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : IsCompactOperator (radial J l p r) := by
  have hs : Real.sqrt r ∈ Ioo (0:ℝ) 1 := by
    refine ⟨Real.sqrt_pos.mpr hr.1, ?_⟩
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact hr.2
  have hs' : Real.sqrt r ∈ Ioc (0:ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have hq : 0 < (1 - Real.sqrt r) / (1 + Real.sqrt r) :=
    div_pos (by linarith [hs.2]) (by linarith [hs.1])
  set q := (1 - Real.sqrt r) / (1 + Real.sqrt r) with hqd
  have hu : 0 < min 1 (2 * q) := lt_min one_pos (by positivity)
  have hqu : 0 ≤ q - min 1 (2 * q) / 2 := by linarith [min_le_right 1 (2 * q)]
  have hT {ι : Type _} (W : Ultrafilter ι) (x : ι → E) (hx : ∀ i, ‖x i‖ ≤ 1) :
      ∃ y, Tendsto (fun i => radial J l p r (x i)) W (𝓝 y) := by
    obtain ⟨y, hy⟩ := D.heat_radial h W hx hs hu (min_le_left _ _)
    refine ⟨J.push (p q) (l (Real.log ((1 + Real.sqrt r) ^ 2 / (4 * Real.sqrt r)))
      (p (q - min 1 (2 * q) / 2) y)), ?_⟩
    have hc := (((J.push (p q)).continuous.comp ((l (Real.log ((1 + Real.sqrt r) ^ 2 /
      (4 * Real.sqrt r)))).continuous.comp (p (q - min 1 (2 * q) / 2)).continuous)).tendsto y).comp hy
    refine hc.congr fun i => ?_
    have he := h.radial_mul hs' hs' (x i)
    rw [Real.mul_self_sqrt hr.1.le] at he
    change J.push (p q) (l _ (p (q - min 1 (2 * q) / 2) (p (min 1 (2 * q) / 2) _))) = _
    rw [← h.add _ _ hqu (by positivity), sub_add_cancel, ← he, radial_apply _ (radial J l p _ _)]
  have hb : TotallyBounded (radial J l p r '' Metric.closedBall 0 1) := by
    classical
    refine totallyBounded_iff_ultrafilter.mpr fun W hW => ?_
    have hm : radial J l p r '' Metric.closedBall 0 1 ∈ W := le_principal_iff.mp hW
    let x (z : E) : E := if hz : z ∈ radial J l p r '' Metric.closedBall 0 1 then hz.choose else 0
    obtain ⟨y, hy⟩ := hT W x fun z => by
      by_cases hz : z ∈ radial J l p r '' Metric.closedBall 0 1
      · simpa only [x, dite_eq_left hz, mem_closedBall_zero_iff] using hz.choose_spec.1
      · simp only [x, dite_eq_right hz, norm_zero, zero_le_one]
    have hi : Tendsto id (W : Filter E) (𝓝 y) := by
      refine hy.congr' ?_
      filter_upwards [hm] with z hz
      simpa only [x, dite_eq_left hz, id] using hz.choose_spec.2
    exact cauchy_nhds.mono hi
  have hc : IsCompact (closure (radial J l p r '' Metric.closedBall 0 1)) :=
    hb.closure.isCompact_of_isClosed isClosed_closure
  refine ⟨_, hc, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0:E) one_pos] with x hx
  exact subset_closure (mem_image_of_mem _ hx)

end Disks

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
