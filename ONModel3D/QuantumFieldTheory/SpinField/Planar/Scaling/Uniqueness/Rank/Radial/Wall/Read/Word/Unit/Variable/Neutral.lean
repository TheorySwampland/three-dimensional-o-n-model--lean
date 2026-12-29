module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Arm.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Neutral.Rotation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Neutral.Rotation

/-! Exterior agreement passes both internal spin symmetry and exact
centering of the magnetic seed to every row of the radial orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit

open Critical Critical.Interaction MeasureTheory Filter
open QFTInfra.Foundation Equator.Law
open Equator.Rigid (Measured normalizedKernel normalizedLaw)
open NonGaussian (betaChi)
open Stress.Multiple.Expansion.Window
open Stress.Shear.Net.Window (Atom radial radial_eq interior_of_valid)
open Thermal.Bond (Observable width)
open Thermal.Bond.Single (Outer.seed)
open Thermal.Bond.Single.History.Moment (DX)
open Thermal.Bond.Single.Barrier.Compact.Variable (Active)
open Thermal.Infrared.Moving.Symmetry (dipole_eq components_push)
open Wall.Read.Symmetry (rotated neutral_of_spin)
open Wall.Read.Word.Variable (Reader response response_eq ExteriorAgreement)
open Wall.Read.Word.Start (raw bounded pair_eq)
open scoped Topology InnerProductSpace

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r t : ℕ → ℕ} {p : Ultrafilter ℕ} {ρ K M : ℝ} {s : Spacing}
    {x : space Q (dimension f Q)}

private theorem raw_rotate (hS : IsRawField S) {n : ℕ} (hn : 0 < n)
    (U : Spin.Frame) (σ : SpinConfiguration 2) :
    raw ν hS f hn (rotate U.symm σ) = raw ν hS f hn σ := by
  simp only [raw,Thermal.Infrared.center,ContinuousMap.sub_apply,ContinuousMap.const_apply,
    Thermal.Infrared.sample,ContinuousMap.coe_mk,rotated hS U,dipole_eq,components_push,U.symm.inner_map_map]

private theorem raw_invariant (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {n k m : ℕ} (hn : 0 < n) (ht : 0 < k)
    (s : Spacing) (g : Fin m → RealTest) (hg : Valid g) :
    Spin.Invariant (fun i : Spin.Color m => ∫ σ,
      raw ν hS f ht σ * observation ν hS f Q (dimension f Q) s
        ⟨⟨m,i,g⟩,interior_of_valid hg⟩ hn σ ∂ν.toMeasure) := by
  intro U i
  let X := fun j : Spin.Color m => observation ν hS f Q (dimension f Q) s
    ⟨⟨m,j,g⟩,interior_of_valid hg⟩ hn
  let Y := fun j : Spin.Color m => fun σ => raw ν hS f ht σ * X j σ
  have hy (j) : Continuous (Y j) := (raw ν hS f ht).continuous.mul (X j).continuous
  have hX (σ) : X i (rotate U.symm σ) = ∑ j, Spin.coefficient U i j * X j σ := by
    let a := reciprocal n hn
    let z := probeUnit ν S f
    let ω := (z a).val • S a σ
    let w := (specimen Q (dimension f Q) s ⟨⟨m,i,g⟩,interior_of_valid hg⟩).test
    change (∏ k, gain Q * ((z a).val • S a (rotate U.symm σ)) (componentTest (i k) (w k))) =
      ∑ j, Spin.coefficient U i j * ∏ k, gain Q * ω (componentTest (j k) (w k))
    have hp := Spin.product_push U ω i w
    rw [rotated hS U z,Finset.prod_mul_distrib]
    exact (congrArg ((∏ _k : Fin m, gain Q) * ·) hp).trans (by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Finset.prod_mul_distrib,mul_left_comm]
        rfl)
  change (∫ σ, Y i σ ∂ν.toMeasure) =
    ∑ j, Spin.coefficient U i j * ∫ σ, Y j σ ∂ν.toMeasure
  have hU := (NonGaussian.Mesh.input_of_free hν).symmetric U.symm
  have he : (∫ σ, Y i σ ∂ν.toMeasure) = ∫ σ, Y i (rotate U.symm σ) ∂ν.toMeasure := by
    rw [← integral_map hU.aemeasurable (hy i).aestronglyMeasurable,hU.map_eq]
  rw [he]
  have hi (j) := (hy j).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  simp only [Y,raw_rotate hS ht,hX,Finset.mul_sum,mul_left_comm (raw ν hS f ht _)]
  rw [integral_finsetSum _ fun j _ => (hi j).const_mul _]
  simp only [integral_const_mul,Y]

private theorem bounded_center (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {n : ℕ} (hn : 0 < n) (h8 : 8 ≤ n) : ∫ σ, bounded ν hS f hn σ ∂ν.toMeasure = 0 := by
  have he := pair_eq hν hS f hn h8 (ContinuousMap.const _ (1:ℝ)) (fun _ _ _ => rfl)
  simpa only [ContinuousMap.const_apply,mul_one,raw,Thermal.Infrared.integral_center] using he

theorem variable_neutral (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hp : Collision.HasProducts (normalizedLaw Q))
    (hK : 0 < K) (hM : 0 < M) (hT : Tendsto r (p : Filter ℕ) atTop)
    (hroom : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i) (ht : ∀ i, 0 < t i)
    (h8 : ∀ᶠ i in p, 8 ≤ t i) (hl : ∀ᶠ i in p, t i ≤ r i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (bounded ν hS f (ht i)))
    {sc : Scales Q (dimension f Q)} (hs : s.val ≤ 1)
    (hx : Word.Variable.Reader ν hS f h.pos p sc s (fun i => bounded ν hS f (ht i)) x) :
    x ∈ Thermal.Dose.Leg.Insert.neutral (normalizedKernel Q) (dimension f Q) ∧
      ⟪x,Thermal.Dose.Neutral.Dipole.vacuum (normalizedKernel Q) (dimension f Q)⟫_ℝ = 0 := by
  have hg := (Thermal.Dose.Sphere.Scale.measured hν hS hf hw h.cluster).1
  have hR : ∀ᶠ i in p, ExteriorAgreement ν (r i) (bounded ν hS f (ht i)) (raw ν hS f (ht i)) := by
    filter_upwards [h8,hl] with i hi hr Y hY
    exact pair_eq hν hS f (ht i) hi Y (hY.mono (Set.compl_subset_compl.mpr
      (Finset.coe_subset.mpr (fun _ hx => mem_box_norm.mpr ((mem_box_norm.mp hx).trans (Nat.cast_le.mpr hr))))))
  have hread := hx.test hν hS hf h hk hp hK hM hT hroom ha hs
  constructor
  · refine neutral_of_spin hν hS hf hw h (Read.Symmetry.point hg.conformal x ?_)
    intro m g hv
    let a (i : Spin.Color m) : Atom := ⟨⟨m,i,g⟩,interior_of_valid hv⟩
    let B k := (DX ν (bounded ν hS f (ht k)) (width 1 (u k)))⁻¹
    let z' k (i : Spin.Color m) := B k * ∫ σ, raw ν hS f (ht k) σ *
      observation ν hS f Q (dimension f Q) s (a i) (h.pos k) σ ∂ν.toMeasure
    refine Read.Symmetry.invariant_of_limit (l := (p : Filter ℕ)) (z := z') ?_ ?_
    · intro k U i
      let V (j : Spin.Color m) := ∫ σ, raw ν hS f (ht k) σ *
        observation ν hS f Q (dimension f Q) s (a j) (h.pos k) σ ∂ν.toMeasure
      have hi : V i = ∑ j, Spin.coefficient U i j * V j :=
        raw_invariant (Q := Q) (f := f) hν hS (h.pos k) (ht k) s g hv U i
      change B k * V i = ∑ j, Spin.coefficient U i j * (B k * V j)
      calc
        _ = B k * ∑ j, Spin.coefficient U i j * V j := congrArg (B k * ·) hi
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
    · intro i
      have he := hread (a i)
      rw [radial_eq hg.conformal (show (a i).val.valid from hv)] at he
      refine he.congr' ?_
      have hr : 0 < s.val/8 := div_pos s.property (by norm_num)
      filter_upwards [hR,Dual.Variable.room hroom hT hr] with k hk' hk''
      exact hk'.response hk''.2 (observation_far ν hS f Q _ _ _ _)
  · rw [← vectorize_constant hg]
    refine tendsto_nhds_unique (hx.measures hν hS hf h hk hp hK hM hT hroom ha hs constant)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [h8] with i hi
    have he (σ) : observation ν hS f Q (dimension f Q) s empty (h.pos i) σ = 1 := by
      let a := reciprocal (u i) (h.pos i)
      let ω := (probeUnit ν S f a).val • S a σ
      let R := specimen Q (dimension f Q) s empty
      exact Fintype.prod_empty (fun i : Fin 0 => gain Q *
        ω (componentTest (N := 2) (R.color i) (R.test i)))
    rw [Word.Variable.measure,constant,Finsupp.linearCombination_single,one_smul,Word.Variable.response_eq]
    simp only [he,mul_one,bounded_center (f := f) hν hS (ht i) hi,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit
end
