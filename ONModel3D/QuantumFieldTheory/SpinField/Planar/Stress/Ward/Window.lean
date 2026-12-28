module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Test
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.TileDerivativeBasic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Small vector windows for the Ward identity. A fixed smooth tile costs one
inverse power of the mesh in each first derivative, uniformly in its center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

open OrderedPhase.Wick (tile tile_apply axisDerivative exists_tile_derivative_bound)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

/-- A compact magnetic window with scale-independent amplitude and scaled gradient. -/
structure WardCell (d M : ℝ) (x : Point 2) (g : SpinTest 2) : Prop where
  support : tsupport ⇑g ⊆ Metric.closedBall x (4 * d)
  value : ∀ y, ‖g y‖ ≤ M
  slope : ∀ i y, ‖wardPartial (SpinSpace 2) i g y‖ ≤ M / d

variable {d M N : ℝ} {x : Point 2} {g : SpinTest 2}

theorem WardCell.compact (h : WardCell d M x g) : HasCompactSupport ⇑g :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h.support

theorem WardCell.mono (hd : 0 < d) (h : WardCell d M x g) (hMN : M ≤ N) : WardCell d N x g :=
  ⟨h.support, fun y => (h.value y).trans hMN, fun i y =>
    (h.slope i y).trans (div_le_div_of_nonneg_right hMN hd.le)⟩

namespace WardGrid

/-- Localize one spin test in the tile about the site `k`. -/
def piece (ψ : RealTest) (hd : 0 < d) (k : Site) (f : SpinTest 2) : SpinTest 2 :=
  SchwartzMap.smulLeftCLM (SpinSpace 2) (tile ψ d hd k) f

theorem piece_apply (ψ : RealTest) (hd : 0 < d) (k : Site) (f : SpinTest 2) (y : Point 2) :
    piece ψ hd k f y = tile ψ d hd k y • f y :=
  SchwartzMap.smulLeftCLM_apply_apply (tile ψ d hd k).hasTemperateGrowth f y

theorem piece_support (ψ : RealTest) (hd : 0 < d) (k : Site) (f : SpinTest 2) :
    tsupport ⇑(piece ψ hd k f) ⊆ tsupport ⇑f ∩ tsupport ⇑(tile ψ d hd k) :=
  SchwartzMap.tsupport_smulLeftCLM_subset _ _

theorem piece_ball {R : ℝ} {ψ : RealTest} (hout : ∀ y, R < ‖y‖ → ψ y = 0)
    (hd : 0 < d) (k : Site) (f : SpinTest 2) :
    tsupport ⇑(piece ψ hd k f) ⊆ Metric.closedBall (latticePoint d k) (R*d) := by
  refine ((piece_support ψ hd k f).trans Set.inter_subset_right).trans
    (closure_minimal ?_ Metric.isClosed_closedBall)
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra! h
  apply hy
  rw [tile_apply]
  apply hout
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le, inv_mul_eq_div]
  exact (lt_div_iff₀ hd).mpr h

theorem piece_partial (ψ : RealTest) (hd : 0 < d) (k : Site) (f : SpinTest 2)
    (i : Fin 3) (y : Point 2) :
    wardPartial (SpinSpace 2) i (piece ψ hd k f) y =
      tile ψ d hd k y • wardPartial (SpinSpace 2) i f y +
        axisDerivative i (tile ψ d hd k) y • f y := by
  have he : ⇑(piece ψ hd k f) = ⇑(tile ψ d hd k) • ⇑f := funext (piece_apply ψ hd k f)
  rw [wardPartial_apply, wardPartial_apply, he,
    fderiv_smul (tile ψ d hd k).differentiableAt f.differentiableAt]
  rfl

private theorem exists_test_bound (f : SpinTest 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ i y, ‖f y‖ ≤ A ∧ ‖wardPartial (SpinSpace 2) i f y‖ ≤ A := by
  let s (g : SpinTest 2) := SchwartzMap.seminorm ℝ 0 0 g
  let p (i : Fin 3) := s (wardPartial (SpinSpace 2) i f)
  have hs (g : SpinTest 2) : 0 ≤ s g := apply_nonneg _ _
  have hp (i : Fin 3) : 0 ≤ p i := hs _
  have ht := Finset.sum_nonneg (s := Finset.univ) fun i _ => hp i
  refine ⟨s f + (∑ i, p i) + 1, add_pos_of_nonneg_of_pos (add_nonneg (hs _) ht) one_pos,
    fun i y => ⟨?_, ?_⟩⟩
  · exact (f.norm_le_seminorm ℝ y).trans
      ((le_add_of_nonneg_right ht).trans (le_add_of_nonneg_right one_pos.le))
  · have hi := Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_univ i)
    exact ((wardPartial (SpinSpace 2) i f).norm_le_seminorm ℝ y).trans
      ((hi.trans (le_add_of_nonneg_left (hs f))).trans (le_add_of_nonneg_right one_pos.le))

theorem exists_piece_bound {ψ : RealTest} (hout : ∀ y, 4 < ‖y‖ → ψ y = 0)
    (f : SpinTest 2) :
    ∃ M : ℝ, 0 < M ∧ ∀ (d : ℝ) (hd : 0 < d), d ≤ 1 → ∀ k : Site,
      WardCell d M (latticePoint d k) (piece ψ hd k f) := by
  obtain ⟨A, hA, ha⟩ := exists_test_bound f
  obtain ⟨B, hB, hb⟩ := exists_tile_derivative_bound ψ
  refine ⟨B*A + B*A, by positivity, fun d hd hd' k =>
    ⟨piece_ball hout hd k f, fun y => ?_, fun i y => ?_⟩⟩
  · rw [piece_apply, norm_smul]
    exact (mul_le_mul (hb d hd k 0 y).1 (ha 0 y).1 (norm_nonneg _) hB.le).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [piece_partial, add_div]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact (mul_le_mul (hb d hd k i y).1 (ha i y).2 (norm_nonneg _) hB.le).trans
        ((le_div_iff₀ hd).mpr (mul_le_of_le_one_right (by positivity) hd'))
    · rw [norm_smul, ← div_mul_eq_mul_div]
      exact mul_le_mul (hb d hd k i y).2.1 (ha i y).1 (norm_nonneg _) (by positivity)

def cutoff : ContDiffBump (0 : Point 2) := ⟨3, 4, by norm_num, by norm_num⟩

/-- A larger cutoff for the second test, constant on an open neighborhood of the first. -/
def outer : RealTest := cutoff.hasCompactSupport.toSchwartzMap cutoff.contDiff

theorem outer_zero (y : Point 2) (hy : 4 < ‖y‖) : outer y = 0 :=
  cutoff.zero_of_le_dist (by rw [dist_zero_right]; exact hy.le)

theorem outer_one (hd : 0 < d) (k : Site) {y : Point 2}
    (hy : dist y (latticePoint d k) < 3*d) :
    tile outer d hd k y = 1 := by
  rw [tile_apply]
  apply cutoff.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hd).le, inv_mul_eq_div]
  exact (div_le_iff₀ hd).mpr (by rw [dist_eq_norm] at hy; exact hy.le)

/-- A residual from the second window never enlarges its original support. -/
theorem residual_support (hd : 0 < d) (k : Site) (f : SpinTest 2) :
    tsupport ⇑(f - piece outer hd k f) ⊆ tsupport ⇑f :=
  (tsupport_sub ⇑f ⇑(piece outer hd k f)).trans
    (Set.union_subset Set.Subset.rfl ((piece_support _ _ _ _).trans Set.inter_subset_left))

/-- A tile of the first window and the residual of the second have disjoint closed supports. -/
theorem residual_disjoint {ψ : RealTest} (hout : ∀ y, 2 < ‖y‖ → ψ y = 0)
    (hd : 0 < d) (k : Site) (f g : SpinTest 2) :
    Disjoint (tsupport ⇑(piece ψ hd k f)) (tsupport ⇑(g - piece outer hd k g)) := by
  refine Set.disjoint_left.mpr fun y hy => notMem_tsupport_iff_eventuallyEq.mpr ?_
  have hmem : y ∈ Metric.ball (latticePoint d k) (3*d) := by
    have h := Metric.mem_closedBall.mp (piece_ball hout hd k f hy)
    exact Metric.mem_ball.mpr (by linarith)
  filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with z hz
  simp only [sub_apply, piece_apply, outer_one hd k (Metric.mem_ball.mp hz), one_smul,
    sub_self, Pi.zero_apply]

/-- A finite partition of the first window and a matching near part of the second.
Only one pair of windows is subdivided at a time. -/
theorem exists_pair {f : SpinTest 2} (hf : HasCompactSupport ⇑f) (g : SpinTest 2) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ d : ℝ, 0 < d → d ≤ 1 →
      ∃ (S : Finset Site) (u w : Site → SpinTest 2),
        (S.card : ℝ) * d^3 ≤ C ∧ (∑ k ∈ S, u k) = f ∧ ∀ k : Site,
          WardCell d M (latticePoint d k) (u k) ∧ WardCell d M (latticePoint d k) (w k) ∧
          tsupport ⇑(u k) ⊆ tsupport ⇑f ∧ tsupport ⇑(g - w k) ⊆ tsupport ⇑g ∧
          Disjoint (tsupport ⇑(u k)) (tsupport ⇑(g - w k)) := by
  obtain ⟨ψ, _, _, hout, hsum⟩ := OrderedPhase.Wick.exists_partition_bump
  obtain ⟨C, hC, hc⟩ := OrderedPhase.Wick.exists_tile_window ψ hout hsum hf.isCompact
  have hout' : ∀ y, 4 < ‖y‖ → ψ y = 0 := fun y hy => hout y (by linarith)
  obtain ⟨M, hM, hm⟩ := exists_piece_bound hout' f
  obtain ⟨N, hN, hn⟩ := exists_piece_bound outer_zero g
  refine ⟨C, max M N, hC, lt_max_of_lt_left hM, fun d hd hd' => ?_⟩
  obtain ⟨S, hcard, hs⟩ := hc d hd hd'
  refine ⟨S, fun k => piece ψ hd k f, fun k => piece outer hd k g, hcard, ?_, fun k =>
    ⟨(hm d hd hd' k).mono hd (le_max_left _ _), (hn d hd hd' k).mono hd (le_max_right _ _),
      (piece_support ψ hd k f).trans Set.inter_subset_left, residual_support hd k g,
      residual_disjoint hout hd k f g⟩⟩
  apply SchwartzMap.ext
  intro y
  simp only [sum_apply, piece_apply, ← Finset.sum_smul]
  by_cases hy : f y = 0
  · rw [hy, smul_zero]
  · rw [hs y (subset_tsupport ⇑f hy), one_smul]

end WardGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
