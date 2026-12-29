module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Cesaro
import Mathlib.Tactic.FunProp

/-! # A finite positive test on the closed convex hull of a rank-one orbit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped InnerProductSpace


open Set InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def score (y : H) : (H →L[ℂ] H) →L[ℝ] ℝ :=
  Complex.reCLM.comp
    (((innerSL ℂ y).comp (ContinuousLinearMap.apply ℂ H y)).restrictScalars ℝ)

private theorem eval (y x : H) : score y (rankOne ℂ x x) = ‖⟪y,x⟫_ℂ‖^2 := by
  change (⟪y,rankOne ℂ x x y⟫_ℂ).re = _
  rw [inner_right_rankOne_apply, ← inner_conj_symm x y, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Only the rank-one operators in a single compact orbit are averaged. -/
def hull (K : Set H) : Set (H →L[ℂ] H) :=
  closure (convexHull ℝ ((fun x => rankOne ℂ x x) '' K))

variable {K : Set H}

theorem rank_continuous : Continuous fun x : H => rankOne ℂ x x :=
  (ContinuousLinearMap.toSpanSingletonLIE ℂ H).continuous.clm_comp (innerSL ℂ).continuous

theorem compact_hull [CompleteSpace H] (h : IsCompact K) : IsCompact (hull K) :=
  (h.image rank_continuous).totallyBounded.convexHull.closure.isCompact_of_isClosed
    isClosed_closure

theorem convex_hull (K : Set H) : Convex ℝ (hull K) :=
  (convex_convexHull ℝ _).closure

theorem rank_mem {x : H} (hx : x ∈ K) : rankOne ℂ x x ∈ hull K :=
  subset_closure (subset_convexHull ℝ _ ⟨x,hx,rfl⟩)

/-- A finite test detects the entire orbit with a strictly positive
minimum. Thus its closed convex hull cannot contain the zero operator. -/
theorem zero_notMem_hull (hk : IsCompact K) (hn : K.Nonempty) (hz : (0 : H) ∉ K) :
    0 ∉ hull K := by
  let W := fun y : H => {x | 0 < ‖⟪y,x⟫_ℂ‖ ^ 2}
  have ho (y) : IsOpen (W y) := isOpen_lt continuous_const (by fun_prop)
  have hcover : K ⊆ ⋃ y, W y := by
    intro x hx
    have h0 : x ≠ 0 := fun h => hz (h ▸ hx)
    exact mem_iUnion.mpr ⟨x, pow_pos (norm_pos_iff.mpr (inner_self_ne_zero.mpr h0)) _⟩
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover W ho hcover
  let f := ∑ y ∈ s, score y
  have hpos (x) (hx : x ∈ K) : 0 < f (rankOne ℂ x x) := by
    obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hs hx)
    simp only [f,sum_apply,eval]
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨y,hy,hy'⟩
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hn (f.continuous.comp rank_continuous).continuousOn
  let A := {a | f (rankOne ℂ x x) ≤ f a}
  have hA : IsClosed A := isClosed_le continuous_const f.continuous
  have hC : Convex ℝ A := (convex_Ici _).linear_preimage f.toLinearMap
  have hsub : (fun z => rankOne ℂ z z) '' K ⊆ A := by
    rintro _ ⟨z,hz,rfl⟩
    exact hmin hz
  intro h
  have hh : f (rankOne ℂ x x) ≤ f 0 := closure_minimal (convexHull_min hsub hC) hA h
  rw [map_zero] at hh
  exact (hpos x hx).not_ge hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
