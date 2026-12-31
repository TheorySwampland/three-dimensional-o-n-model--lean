module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Vacuum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Dagger
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Coarse.Column
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Pairing

/-! Evaluate thermal finite-digit matrix units on the vacuum by
taking limits of their two prescribed rows. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Config Row)
open UniqueCFT.Entropy
open Length (Band)
open scoped Topology InnerProductSpace


open Surface.Plane.Edge (digit digit_strong)
open Surface.Plane.Edge.Coarse (sampleVector wave_coord restrict_le reduction_limit eventually_total)
open Light.Edge.Coarse (act act_of_subset act_bound single_coord replace replace_unique
  split_restrict split_rest)
open Light.Plane (atom atom_empty)
open scoped Matrix.Norms.L2Operator

variable (β : Band) {s : Finset Bit}

private theorem wave_entry {p : Index} (hs : s ⊆ Patch.total p) (a b : Row s) :
    inner ℂ (sampleVector β p) (act s (Matrix.single a b 1) p (sampleVector β p)) =
      (reduction (data (sample β p.2.1)) s (Patch.total p \ s) a b : ℂ) := by
  let e := split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hs)
  rw [act_of_subset _ hs, PiLp.inner_apply, ← Equiv.sum_comp e.symm,
    Fintype.sum_prod_type, reduction_apply, Complex.ofReal_sum, Finset.sum_eq_single a]
  · apply Finset.sum_congr rfl
    intro r _
    let q := e.symm (a,r)
    let q' := e.symm (b,r)
    have hrep : replace hs b q = q' :=
      (replace_unique hs (split_restrict hs b r) ((split_rest hs b r).trans (split_rest hs a r).symm)).symm
    change inner ℂ ((sampleVector β p).ofLp q)
      ((Wave.onRegion hs (Matrix.single a b 1) (sampleVector β p)).ofLp q) = _
    rw [single_coord, split_restrict hs, ite_eq_left rfl, hrep,
      wave_coord, wave_coord, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
    simp only [UniqueCFT.Entropy.weight, q, q', e, cylinder_split_symm]
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro r _
    rw [single_coord, split_restrict hs, ite_eq_right hx, inner_zero_right]
  · simp

attribute [local irreducible] restrict digit

set_option maxHeartbeats 1200000 in
theorem vacuum_entry_forward (x y : Row s) :
    inner ℂ (unitVector β) (digit β s (Matrix.single x y 1) (unitVector β)) =
      (localState (data (XY.freeState β)) s x y : ℂ) := by
  let Ω := unitVector β
  let M := Matrix.single x y (1 : ℂ)
  have hΩ : ‖Ω‖ = 1 := UniqueCFT.Entropy.Planar.norm_vacuum _ _
  let z : Row (∅ : Finset Bit) := fun _ => false
  have hvac : Ω = atom (XY.freeState β) z := Subtype.ext (atom_empty (XY.freeState β) z).symm
  have h₀ : Tendsto (fun p => ‖restrict β p Ω - sampleVector β p‖) (mesh atTop) (𝓝 0) := by
    rw [hvac]
    simpa only [sampleAtom_empty, sampleVector] using atom_limit β atTop z
  have hdim := Edge.digit_matrix_limit β s M (digit β s M) (digit_strong β s M atTop) Ω Ω
  have hred := (Complex.continuous_ofReal.tendsto _).comp (reduction_limit β atTop x y)
  have hfin : Tendsto (fun p => inner ℂ (sampleVector β p) (act s M p (sampleVector β p)))
      (mesh atTop) (𝓝 (localState (data (XY.freeState β)) s x y : ℂ)) := by
    refine hred.congr' ?_
    filter_upwards [eventually_total β atTop s] with p hp
    exact (wave_entry β hp x y).symm
  refine tendsto_nhds_unique hdim (tendsto_of_tendsto_of_dist hfin ?_)
  have hsmall := h₀.const_mul (2*‖M‖)
  rw [mul_zero] at hsmall
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hsmall
  let A := act s M p
  let u := restrict β p Ω
  let v := sampleVector β p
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

theorem vacuum_entry (x y : Row s) :
    inner ℂ (unitVector β) (digit β s (Matrix.single y x 1) (unitVector β)) =
      (localState (data (XY.freeState β)) s x y : ℂ) := by
  have h := congrFun (congrFun (localState_posSemidef (data (XY.freeState β)) s).isHermitian.eq x) y
  have hs : localState (data (XY.freeState β)) s y x = localState (data (XY.freeState β)) s x y := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using h
  rw [vacuum_entry_forward β y x, hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality
end
