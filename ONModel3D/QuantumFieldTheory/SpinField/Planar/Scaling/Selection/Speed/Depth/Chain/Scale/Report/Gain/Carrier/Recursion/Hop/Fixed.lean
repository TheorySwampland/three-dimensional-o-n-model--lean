module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Columns
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Primary
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The block sum on symmetric states. The modes up to energy three give
exact readings, and the kernel of these readings is contracted for every
large block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop

open Filter Finset Critical MeasureTheory Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Annulus.Symmetry (average average_apply average_mem average_fixed
  inner_average average_flow action fixed fixedEigen mem_eigen)
open Selection.Network.Eliminate (low step decay)
open Stress.Insertion.Radial (Band Eigen Lowest UnitRadius flow)
open Stress.Multiple.Expansion (Modes modes Index)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) {m : ℕ}
local notation "G" => magneticExtension (normalizedKernel Q)

theorem average_norm (z : space Q Δ) : ‖average s ho z‖ ≤ ‖z‖ := by
  rw [average_apply,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hc : (0:ℝ) < Fintype.card Recovery.Letter.Restart.Symmetry.Group3 :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [inv_mul_le_iff₀ hc]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [LinearIsometryEquiv.norm_map,sum_const,card_univ,nsmul_eq_mul]

theorem average_symm (y z : space Q Δ) : ⟪average s ho y,z⟫ = ⟪y,average s ho z⟫ := by
  have h₁ := inner_average s ho y (average_mem s ho z)
  have h₂ := inner_average s ho z (average_mem s ho y)
  exact ((real_inner_comm _ _).trans h₂.symm).trans ((real_inner_comm _ _).trans h₁)

/-- The block sum between symmetric states. -/
def evenHop (hm : 8 ≤ width m) : space Q Δ →L[ℝ] space Q Δ :=
  (average s ho).comp ((blockHop s h hm).comp (average s ho))

/-- The modes up to energy three. -/
def bandModes : Modes G Δ 3 := modes s.geometry.conformal s.geometry.bounded (s.finite 3)

/-- The symmetric part of one mode. -/
def evenMode (i : Index G Δ 3) : space Q Δ := average s ho ((bandModes s).basis i).val

theorem evenMode_inner (i : Index G Δ 3) (z : space Q Δ) :
    ⟪evenMode s ho i,z⟫ = ⟪((bandModes s).basis i).val,average s ho z⟫ := by
  unfold evenMode
  generalize ((bandModes s).basis i).val = v
  exact average_symm s ho v z

theorem evenMode_eigen (i : Index G Δ 3) : Eigen G Δ ((bandModes s).degree i) (evenMode s ho i) := by
  intro t ht
  unfold evenMode
  rw [← average_flow s ho ht,(bandModes s).law i t ht,map_smul]

variable {ν : Collision.State} (a : Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Sample ν
    (normalizedKernel Q))

include a in
theorem evenMode_lowest (hΔ : 1/2 < Δ) (i : Index G Δ 3) : Lowest (evenMode s ho i) :=
  (Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.primary s ho a hΔ
    ((bandModes s).range i).2 (Submodule.mem_inf.mpr
      ⟨mem_eigen.mpr (evenMode_eigen s ho i),average_mem s ho _⟩)).2

theorem evenHop_apply (hm : 8 ≤ width m) (z : space Q Δ) :
    evenHop s h ho hm z = average s ho (blockHop s h hm (average s ho z)) := by
  unfold evenHop
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]

include a in
/-- One reading of the symmetric block sum. -/
theorem evenHop_read (hΔ : 1/2 < Δ) (hm : 8 ≤ width m) {u : space Q Δ} {d : ℝ} (hd : d ≤ 3)
    (hu : u ∈ fixedEigen s ho d) (z : space Q Δ) :
    ⟪u,evenHop s h ho hm z⟫ = (width m:ℝ)^(3-d)*⟪u,z⟫ := by
  have hl : Lowest u :=
    (Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.primary s ho a hΔ hd hu).2
  have hfix : average s ho u = u := average_fixed s ho hu.2
  have h₁ := average_symm s ho u (blockHop s h hm (average s ho z))
  have h₂ := average_symm s ho u z
  rw [hfix] at h₁ h₂
  rw [evenHop_apply,← h₁,blockHop_lowest s h hm (mem_eigen.mp hu.1) hl,h₂]

/-- A state without readings is orthogonal to the whole band. -/
theorem band_zero {z : space Q Δ} (hz : ∀ i, ⟪evenMode s ho i,z⟫ = 0) {v : space Q Δ}
    (hv : v ∈ Band G Δ 3) : ⟪v,average s ho z⟫ = 0 := by
  let b := (bandModes s).basis
  have h₁ : v = ∑ i, b.repr ⟨v,hv⟩ i • (b i).val := by
    have h₂ := congrArg Subtype.val (b.sum_repr ⟨v,hv⟩)
    rw [Submodule.coe_sum] at h₂
    exact h₂.symm
  rw [h₁,sum_inner]
  refine sum_eq_zero fun i _ => ?_
  have h₂ : ⟪(b i).val,average s ho z⟫ = 0 := (evenMode_inner s ho i z).symm.trans (hz i)
  rw [real_inner_smul_left,h₂,mul_zero]

/-- The rate of the block sum above the band. -/
def highRate (m : ℕ) (p : ℝ) : ℝ := (width m:ℝ)^3*(8/(width m:ℝ))^p

theorem highRate_small {p : ℝ} (hp : 3 < p) : Tendsto (fun m => highRate m p) atTop (𝓝 0) := by
  have hw : Tendsto (fun m : ℕ => (width m:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun m => ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast (show m ≤ width m by unfold width; omega)
  have h₁ := ((tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp hw).const_mul ((8:ℝ)^p)
  rw [mul_zero] at h₁
  refine h₁.congr fun m => ?_
  have hw₀ : (0:ℝ) < width m := Nat.cast_pos.mpr (width_pos m)
  unfold highRate
  rw [Real.div_rpow (by norm_num) hw₀.le,div_eq_mul_inv,← Real.rpow_neg hw₀.le]
  change (8:ℝ)^p*(width m:ℝ)^(-(p-3)) = _
  rw [show -(p-3) = 3+-p by ring,Real.rpow_add hw₀,← Real.rpow_natCast (width m:ℝ) 3]
  push_cast
  ring

theorem evenHop_norm (hm : 8 ≤ width m) (z : space Q Δ) : ‖evenHop s h ho hm z‖ ≤
    (width m:ℝ)^3*‖flow G Δ (8/(width m:ℝ)) (average s ho z)‖ :=
  (average_norm s ho _).trans (blockHop_norm s h hm _)

include a in
theorem evenHop_columns (hΔ : 1/2 < Δ) {p : ℝ} (hp : 3 < p) (hlow : low Q Δ p = low Q Δ 3)
    (hm : 8 ≤ width m) : Columns (evenHop s h ho hm) (fun i => innerSL ℝ (evenMode s ho i))
      (fun i => (width m:ℝ)^(3-(bandModes s).degree i)) (highRate m p) := by
  have hw₀ : (0:ℝ) < width m := Nat.cast_pos.mpr (width_pos m)
  have ht : UnitRadius (8/(width m:ℝ)) := ⟨by positivity,(div_le_one hw₀).mpr (by exact_mod_cast hm)⟩
  refine ⟨fun i z => ?_,fun i => Real.rpow_pos_of_pos hw₀ _,by unfold highRate; positivity,fun z hz => ?_⟩
  · exact evenHop_read s h ho a hΔ hm ((bandModes s).range i).2 (Submodule.mem_inf.mpr
      ⟨mem_eigen.mpr (evenMode_eigen s ho i),average_mem s ho _⟩) z
  · refine (evenHop_norm s h ho hm z).trans ?_
    have hfin : FiniteDimensional ℝ (low Q Δ p) := s.finite p
    let g := (low Q Δ p).orthogonalProjectionOnto
    have hg : g (average s ho z) = 0 := by
      refine Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr ((Submodule.mem_orthogonal _ _).mpr fun v hv => ?_)
      have hv' : v ∈ low Q Δ 3 := by rwa [hlow] at hv
      exact band_zero s ho hz hv'
    have h₁ := decay (g := g) s (by linarith only [hp]) ht (δ := 0) (by rw [sub_self]; exact (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x => by simp)) hg
    rw [zero_add] at h₁
    unfold highRate
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (average_norm s ho z) (by positivity)

include a in
/-- Slow orbits of the symmetric block sum are constant. -/
theorem evenHop_still (hΔ : 1/2 < Δ) {p : ℝ} (hp : 3 < p) (hlow : low Q Δ p = low Q Δ 3)
    (hm : 8 ≤ width m) (hsmall : highRate m p < 1) : ∃ γ₀ > (0:ℝ), ∀ γ, 0 ≤ γ → γ ≤ γ₀ →
      highRate m p*Real.exp γ < 1 ∧ Still (evenHop s h ho hm) γ := by
  have hcol := evenHop_columns s h ho a hΔ hp hlow hm
  let A (i : Index G Δ 3) := (width m:ℝ)^(3-(bandModes s).degree i)
  have h₁ : ∀ᶠ γ in 𝓝 (0:ℝ), highRate m p*Real.exp γ < 1 := by
    have : Tendsto (fun γ : ℝ => highRate m p*Real.exp γ) (𝓝 0) (𝓝 (highRate m p*Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).const_mul _
    rw [Real.exp_zero,mul_one] at this
    exact this.eventually (gt_mem_nhds hsmall)
  have h₂ : ∀ᶠ γ in 𝓝 (0:ℝ), ∀ i, A i = 1 ∨ A i < Real.exp (-γ) ∨ Real.exp γ < A i := by
    refine eventually_all.mpr fun i => ?_
    rcases lt_trichotomy (A i) 1 with hi | hi | hi
    · have : Tendsto (fun γ : ℝ => Real.exp (-γ)) (𝓝 0) (𝓝 (Real.exp (-0))) :=
        (Real.continuous_exp.comp continuous_neg).tendsto 0
      rw [neg_zero,Real.exp_zero] at this
      exact (this.eventually (lt_mem_nhds hi)).mono fun _ hx => .inr (.inl hx)
    · exact .of_forall fun _ => .inl hi
    · have := Real.continuous_exp.tendsto 0
      rw [Real.exp_zero] at this
      exact (this.eventually (gt_mem_nhds hi)).mono fun _ hx => .inr (.inr hx)
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp (h₁.and h₂)
  refine ⟨ε/2,half_pos hε,fun γ hγ₀ hγ => ?_⟩
  obtain ⟨h₃,h₄⟩ := hball (y := γ) (by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hγ₀]
    linarith only [hγ,hε])
  exact ⟨h₃,hcol.still hγ₀ h₃ h₄⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop
end
