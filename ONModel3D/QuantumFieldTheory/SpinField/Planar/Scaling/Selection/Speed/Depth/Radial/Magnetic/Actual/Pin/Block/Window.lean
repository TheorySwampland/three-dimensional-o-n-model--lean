module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Block.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Block.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop.Stable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For all large block ratios the fixed wall estimates yield the
pinned solver for every moving array converging to the lattice kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Block

open Critical MeasureTheory Stress
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Selection.Network.Eliminate (low)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixed fixed_closed fixedEigen fixedEigen_finite
  average_mem mem_eigen)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Shear.Positive (vacuum)
open Chain.Scale.Report.Gain.Carrier.Spin (vacuum_fixed)
open Chain.Scale.Report.Gain.Carrier.Recursion.Hop
open scoped RealInnerProductSpace Classical
open Filter
open Chain.Scale.Report.Gain.Carrier.Recursion (Moving)
open Chain.Scale.Report.Gain.Carrier.Spin (wallMap wallMap_contract fixedMatrix)
open Selection.Network.Height.Window (inner outer synth)
open Selection.Letter.Packet.Field.Plane (chamber remote)
open Selection.Letter.Packet.Field.Annulus.Symmetry.Physical
open ContinuousLinearMap (adjoint)
open scoped Topology

structure Rates (R : Spacing) (m : ℕ) (p : ℝ) : Prop where
  positive : 0 < m
  wide : 8 ≤ width m
  room : 8 ≤ (width m : ℝ) * R.val
  high : highRate m p < 1
  residual : wideRate R m p ((m:ℝ)^(-p)) < 1

theorem rates (R : Spacing) {p : ℝ} (hp : 3 < p) :
    ∀ᶠ m : ℕ in atTop, Rates R m p := by
  have hw : Tendsto (fun m : ℕ => (width m : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun m => ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast (show m ≤ width m by unfold width; omega)
  filter_upwards [eventually_ge_atTop 4,hw.eventually_ge_atTop (8/R.val),
    (highRate_small hp).eventually (gt_mem_nhds zero_lt_one),
    (wideRate_small R hp).eventually (gt_mem_nhds zero_lt_one)] with m hm h h₁ h₂
  exact ⟨by omega,by unfold width; omega,(div_le_iff₀ R.property).mp h,h₁,h₂⟩

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)
    {ν : Collision.State} (a : Annulus.Symmetry.Physical.Sample ν (normalizedKernel Q))
    (h : Joint Q) (hΔ : 1/2 < Δ) (hm : 8 ≤ width m)

local notation "X" => fixedEigen v.system v.orthogonal 3
local notation "Z" => vacuum (normalizedKernel Q) Δ

variable {p : ℝ} {R c : Spacing} [FiniteDimensional ℝ (low Q Δ p)]
    (hc : c.val ≤ R.val) (hR : R.val ≤ 1) {I : Type} [Fintype I]
    (e : OrthonormalBasis I ℝ (low Q Δ p)) (F : I → Selection.Network.Height.Window.readings (chamber 0 c))
    (Y : I → Selection.Network.Height.Window.readings (remote 0 unit))

local notation "f₀" => wallMap v.system e hc F
local notation "g₀" => wideRow R (adjoint (synth e (outer v.system ∘ Y)))
local notation "f₁" => synth e (inner v.system (hc.trans hR) ∘ F)
local notation "g₁" => adjoint (synth e (outer v.system ∘ Y))
local notation "b" => e.toBasis.equivFunL

theorem remainder_bound (hp : 3 < p) (hr : Rates R m p) (hf : ‖f₁‖ ≤ 2)
    (hg : ‖g₁‖ ≤ 2) (he : ‖(g₁).comp f₁ - 1‖ ≤ 1/4)
    (hd : (m:ℝ)^p * ‖g₁ - (low Q Δ p).orthogonalProjectionOnto‖ ≤ 1) :
    ‖remainder (hop v a h hΔ hm) (emit v a h hΔ hm b f₀) (observe v b f₀ g₀)‖ ≤
      wideRate R m p ((m:ℝ)^(-p)) := by
  have hm₀ : (0:ℝ) < m := Nat.cast_pos.mpr hr.positive
  have hδ : ‖g₁ - (low Q Δ p).orthogonalProjectionOnto‖ ≤ (m:ℝ)^(-p) := by
    rw [Real.rpow_neg hm₀.le,inv_eq_one_div,le_div_iff₀ (Real.rpow_pos_of_pos hm₀ _),mul_comm]
    exact hd
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    have hR₀ : 0 < R.val := R.property
    unfold wideRate
    positivity) fun x => ?_
  obtain ⟨hx,hx'⟩ := (mem_sector v).mp x.property
  rw [← Submodule.norm_coe,remainder_apply]
  exact wide_norm v.system h v.orthogonal a hΔ hm (p := p) (f := f₁) (f' := f₀) (g := g₁)
    (by linarith only [hp])
    (vacuum_fixed v.system v.orthogonal) (Vacuum.norm_one v.system) hR hr.room
    (wallMap_contract v.system e hc hR F) hf hg (Real.rpow_nonneg hm₀.le _) hδ
    (he.trans (by norm_num)) hx hx'

variable {σ : Type*} {l : Filter σ} {K : σ → ℕ} {δ L : ℝ}
    {V : σ → ℤ → ℕ → (I → ℝ) →L[ℝ] I → ℝ}

theorem window (hp : 3 < p) (hlow : low Q Δ p = low Q Δ 3) (hr : Rates R m p)
    (hf : ‖f₁‖ ≤ 2) (hg : ‖g₁‖ ≤ 2) (he : ‖(g₁).comp f₁ - 1‖ ≤ 1/4)
    (hd : (m:ℝ)^p * ‖g₁ - (low Q Δ p).orthogonalProjectionOnto‖ ≤ 1)
    (hδ : 0 < δ) (hv : Moving l K V
      (fixedMatrix v.system h v.orthogonal hm hc e F Y) δ L) :
    ∃ (d : Window l K V X) (B : X →L[ℝ] sector v),
      (∀ x, project v (B x) = x) ∧ (∀ x, hop v a h hΔ hm (B x) = B x) ∧
      d.pin = (observe v b f₀ g₀).comp B := by
  have := fixedEigen_finite v.system v.orthogonal 3
  obtain ⟨ρ,hρ,C,hC,M,hM⟩ := mode v a h hΔ hm hp hlow hr.high
  have hu := remainder_bound v a h hΔ hm hc hR e F Y hp hr hf hg he hd
  rw [fixedMatrix,← matrix v a h hΔ hm] at hv
  obtain ⟨d,hd',_⟩ := Pin.window hM hρ hC hδ hu hr.residual hv
  refine ⟨d,M.anchor,hM.anchor,fun x => ?_,hd'⟩
  rw [← hM.fixed x,ContinuousLinearMap.id_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Block
end
