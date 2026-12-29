module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Dagger
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Dagger
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Pairing

/-! The vacuum expectation of a fixed matrix unit is the corresponding local density entry. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Light
open Light.Edge (digit digit_strong)
open Light.Edge.Coarse
open Light.Plane (Whole vacuum restrict atom atom_empty atom_limit sampleAtom_empty)
open Equator.Plane (Bit data sample)
open Equator.Plane.Bridge (Config Row)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

attribute [local irreducible] Light.Plane.restrict

variable {ν : ProbabilityMeasure Config} {s : Finset Bit}

private theorem wave_entry {p : Index} (hs : s ⊆ Patch.total p) (a b : Row s) :
    inner ℂ (Wave.state.val p) (act s (Matrix.single a b 1) p (Wave.state.val p)) =
      (reduction (data (sample p.2.1)) s (Patch.total p \ s) a b : ℂ) := by
  let e := split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hs)
  rw [act_of_subset _ hs, PiLp.inner_apply, ← Equiv.sum_comp e.symm,
    Fintype.sum_prod_type, reduction_apply, Complex.ofReal_sum, Finset.sum_eq_single a]
  · apply Finset.sum_congr rfl
    intro r _
    let q := e.symm (a,r)
    let q' := e.symm (b,r)
    have hrep : replace hs b q = q' :=
      (replace_unique hs (split_restrict hs b r) ((split_rest hs b r).trans (split_rest hs a r).symm)).symm
    change inner ℂ ((Wave.state.val p).ofLp q)
      ((Wave.onRegion hs (Matrix.single a b 1) (Wave.state.val p)).ofLp q) = _
    rw [single_coord, split_restrict hs, ite_eq_left rfl, hrep,
      wave_coord, wave_coord, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
    simp only [UniqueCFT.Entropy.weight, q, q', e, cylinder_split_symm]
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro r _
    rw [single_coord, split_restrict hs, ite_eq_right hx, inner_zero_right]
  · simp

theorem vacuum_entry_forward (hν : IsFreeBoundaryState betaChi ν) (x y : Row s) :
    inner ℂ ((vacuum ν).val 0) (digit hν s (Matrix.single x y 1) ((vacuum ν).val 0)) =
      (localState (data ν) s x y : ℂ) := by
  let Ω := (vacuum ν).val 0
  let M := Matrix.single x y (1 : ℂ)
  have hΩ : ‖Ω‖ = 1 := UniqueCFT.Entropy.Planar.norm_vacuum _ _
  let z : Row (∅ : Finset Bit) := fun _ => false
  have hvac : Ω = atom ν z := Subtype.ext (atom_empty ν z).symm
  have h₀ : Tendsto (fun p => ‖restrict ν p Ω - Wave.state.val p‖) (mesh atTop) (𝓝 0) := by
    rw [hvac]
    simpa only [sampleAtom_empty] using atom_limit hν atTop z
  have hdim := Light.Edge.digit_matrix_limit hν s M (digit hν s M) (digit_strong hν s M atTop) Ω Ω
  have hred := (Complex.continuous_ofReal.tendsto _).comp (reduction_limit hν atTop x y)
  have hfin : Tendsto (fun p => inner ℂ (Wave.state.val p) (act s M p (Wave.state.val p)))
      (mesh atTop) (𝓝 (localState (data ν) s x y : ℂ)) := by
    refine hred.congr' ?_
    filter_upwards [eventually_total hν atTop s] with p hp
    exact (wave_entry hp x y).symm
  refine tendsto_nhds_unique hdim (tendsto_of_tendsto_of_dist hfin ?_)
  have hsmall := h₀.const_mul (2*‖M‖)
  rw [mul_zero] at hsmall
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hsmall
  let A := act s M p
  let u := restrict ν p Ω
  let v := Wave.state.val p
  have hu : ‖u‖ ≤ 1 := (restrict_le p Ω).trans_eq hΩ
  have hv : ‖v‖ ≤ 1 := (Wave.norm_full _ _).le
  have hA (w : Wave.Layer p) : ‖A w‖ ≤ ‖M‖*‖w‖ :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right (act_bound M p) (norm_nonneg _))
  have hAu : ‖A u‖ ≤ ‖M‖ :=
    (hA u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  have h₁ : ‖inner ℂ (u-v) (A u)‖ ≤ ‖u-v‖*‖M‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hAu (norm_nonneg _))
  have h₂ : ‖inner ℂ v (A (u-v))‖ ≤ ‖M‖*‖u-v‖ :=
    (norm_inner_le_norm _ _).trans
      (((mul_le_of_le_one_left (norm_nonneg _) hv)).trans (hA _))
  change dist (inner ℂ v (A v)) (inner ℂ u (A u)) ≤ 2*‖M‖*‖u-v‖
  rw [dist_comm, dist_eq_norm]
  have hsub := norm_sub_le_norm_sub_add_norm_sub (inner ℂ u (A u)) (inner ℂ v (A u)) (inner ℂ v (A v))
  rw [← inner_sub_left, ← inner_sub_right, ← map_sub] at hsub
  exact (hsub.trans (add_le_add h₁ h₂)).trans_eq (by ring)

theorem vacuum_entry (hν : IsFreeBoundaryState betaChi ν) (x y : Row s) :
    inner ℂ ((vacuum ν).val 0) (digit hν s (Matrix.single y x 1) ((vacuum ν).val 0)) =
      (localState (data ν) s x y : ℂ) := by
  have h := congrFun (congrFun (localState_posSemidef (data ν) s).isHermitian.eq x) y
  have hs : localState (data ν) s y x = localState (data ν) s x y := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using h
  rw [vacuum_entry_forward hν y x, hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
