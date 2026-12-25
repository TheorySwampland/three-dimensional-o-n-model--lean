module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity.Site
import Mathlib.Tactic

/-! The geometry of the cut-off Newton potential of a site outside a box. Its difference to a
function which is the potential near the box splits into test functions beyond the faces of
the box, steep/capacity.md, support and harmonicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity

open Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian)

/-- The geometry of the cut-off potential: a radius of the collar and a large radius. -/
theorem exists_cut {l u : Fin 3 → ℝ} {y : Space} {ψ : Space → ℝ} {O : Set Space} (hO : IsOpen O)
    (hB : {x : Space | ∀ k, l k ≤ x k ∧ x k ≤ u k} ⊆ O) (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) (hy : y ∉ closure O) (he : ∀ x ∈ O, ψ x = ‖x - y‖⁻¹) :
    ∃ (δ : ℝ) (p : Fin 3 × Bool) (M₀ : ℝ), 0 < δ ∧ 3 * δ ≤ height l u p y ∧
      ∀ M : ℝ, M₀ ≤ M → 1 ≤ M ∧ 2 * (‖y‖ + 2 * δ) ≤ M ∧ tsupport ψ ⊆ Metric.ball 0 M ∧
        ∃ (c : ℝ) (χ : Fin 3 × Bool → Space → ℝ), 0 < c ∧
          (∀ q, ContDiff ℝ 2 (χ q) ∧ HasCompactSupport (χ q) ∧
            tsupport (χ q) ⊆ Metric.ball 0 (2 * M) ∧ ∀ x ∈ tsupport (χ q), c ≤ height l u q x) ∧
          ∀ x, laplacian (fun x => pole δ M y x + (-1) * ψ x) x = ∑ q, laplacian (χ q) x := by
  have hout (x : Space) (hx : x ∉ O) : ∃ p, 0 < height l u p x := by
    by_contra! h
    exact hx (hB (height_nonpos.mp h))
  obtain ⟨p, hp⟩ := hout y fun h => hy (subset_closure h)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl y hy
  obtain ⟨ρ, hρ⟩ := hc.isBounded.exists_norm_le
  let δ := min (r / 2) (height l u p y / 3)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδr : 3 / 2 * δ ≤ r := by linarith [min_le_left (r / 2) (height l u p y / 3)]
  refine ⟨δ, p, max (max 1 (ρ + 1)) (2 * (‖y‖ + 2 * δ)), hδ, by
    linarith [min_le_right (r / 2) (height l u p y / 3)], fun M hM => ?_⟩
  have h1 : 1 ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have h2 : ρ + 1 ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have h3 : 2 * (‖y‖ + 2 * δ) ≤ M := (le_max_right _ _).trans hM
  have hM0 : 0 < M := by linarith
  have hψM : tsupport ψ ⊆ Metric.ball 0 M := fun x hx =>
    mem_ball_zero_iff.mpr (by linarith [hρ x hx])
  refine ⟨h1, h3, hψM, ?_⟩
  let X (x : Space) : ℝ := pole δ M y x + (-1) * ψ x
  have hX : ContDiff ℝ 2 X := (contDiff_pole hδ M y).add (contDiff_const.mul hψ)
  have hXs : tsupport X ⊆ Metric.closedBall 0 (3 / 2 * M) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    by_contra h4
    rw [mem_closedBall_zero_iff, not_le] at h4
    refine hx ?_
    have h5 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      have := mem_ball_zero_iff.mp (hψM h)
      linarith
    simp only [X, pole, sub_zero, Chain.cap_zero hM0 h4.le, h5]
    ring
  have hXc : HasCompactSupport X := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport X) hXs
  have hXO : tsupport X ⊆ Oᶜ := by
    refine closure_minimal (fun x hx hxO => hx ?_) hO.isClosed_compl
    have hxy : r ≤ ‖x - y‖ := by
      by_contra! h4
      exact hball (mem_ball_iff_norm.mpr h4) (subset_closure hxO)
    have h4 : ψ x ≠ 0 := by
      rw [he x hxO]
      exact (inv_pos.mpr (hr.trans_le hxy)).ne'
    have h5 : ‖x‖ ≤ M := (mem_ball_zero_iff.mp (hψM (subset_closure h4))).le
    simp only [X, pole, sub_zero, Chain.cap_one hM0 h5, Chain.source_eq hδ (hδr.trans hxy), he x hxO]
    ring
  obtain ⟨c, χ, hc0, hχ, hsum⟩ := Tensor.exists_split_family (contDiff_height l u) hX hXc
    fun x hx => hout x (hXO hx)
  refine ⟨c, χ, hc0, fun q => ⟨(hχ q).1, (hχ q).2.1, fun x hx => ?_, (hχ q).2.2.2⟩, hsum⟩
  have h4 := mem_closedBall_zero_iff.mp (hXs ((hχ q).2.2.1 hx))
  exact mem_ball_zero_iff.mpr (by linarith)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity
end
