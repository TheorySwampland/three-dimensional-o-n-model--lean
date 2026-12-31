module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Low.Chart

/-! At the magnetic threshold the orthogonal complement of the vacuum embeds into the two central spin readings. The estimate needs only the reference odd limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical hiding halfTurn
open MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Cell

open Filter
open Planar.Recovery.Layer.Match
open Planar.Recovery.Layer.Match.Sphere.Row (pair)
open Stress.Shear.Net.Window (Atom radial)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology
open Network.Flow
open Network.Eliminate (low)
open Equator.Rigid (normalizedKernel)
open Letter.Packet.Field.Annulus.Symmetry (action action_band halfTurn)
open Letter.Packet.Field.Annulus.Symmetry.Physical (Sample)
open Letter.Packet.Field.Annulus.Symmetry
open Stress.Fusion.Odd (Full)
open Stress.Fusion.Odd.Magnet (state projection)
open Stress.Fusion.Odd.Layer (normalized eventually_unit)
open Stress.Insertion.Radial (band_lower)
open Speed.Depth.Radial.Magnetic.Spin (odd_of_half)

variable {G : Reference.Source} {X Y : Sphere.Row}
    {ν : Collision.State} (s : Spectrum Q Δ)

local notation "K₀" => normalizedKernel Q
local notation "J" => action s.system s.orthogonal halfTurn

theorem odd_zero (hf : Full K₀ Δ) {x : Hall K₀ Δ}
    (hx : x ∈ low Q Δ Δ) (hJ : J x = -x) (hv : ∀ i, ⟪x,state K₀ Δ i⟫ = 0) : x = 0 := by
  have hu := s.system.geometry.odd_limit hf s.positive.le
    (odd_of_half s.system s.orthogonal hJ)
  have hp : projection K₀ Δ x = 0 := by
    simp only [projection,hv,zero_smul,Finset.sum_const_zero]
  rw [hp] at hu
  apply norm_le_zero_iff.mp
  have hu' := hu.norm
  rw [norm_zero] at hu'
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hu' ?_
  filter_upwards [eventually_unit] with t ht
  have h := band_lower s.system.geometry.conformal s.system.geometry.bounded hx ht
  rw [Real.rpow_neg ht.1.le] at h
  simpa only [Stress.Fusion.Odd.Layer.normalized,_root_.smul_apply,norm_smul_of_nonneg
    (inv_pos.mpr (Real.rpow_pos_of_pos ht.1 Δ)).le] using h

include s in
theorem zero (ha : Physical.Sample ν K₀) (hf : Full K₀ Δ)
    {x : Hall K₀ Δ} (hx : x ∈ low Q Δ Δ) (h : ⟪x,vacuum K₀ Δ⟫ = 0)
    (hv : ∀ i, ⟪x,state K₀ Δ i⟫ = 0) : x = 0 := by
  have hj : J (J x) = x := by
    change (J * J) x = x
    rw [← map_mul,show halfTurn * halfTurn = 1 from rfl,map_one]
    rfl
  have he : J (x+J x) = x+J x := by rw [map_add,hj,add_comm]
  have hb := (low Q Δ Δ).add_mem hx
    (action_band s.system s.orthogonal Δ halfTurn x hx)
  have ht := Physical.Vacuum.simple s.system s.orthogonal ha s.positive
    (by linarith only [s.positive] : Δ < 2*Δ) hb he
  have h₁ := (J).inner_map_map x (vacuum K₀ Δ)
  rw [Physical.Vacuum.half_vacuum,h] at h₁
  rw [inner_add_left,h,h₁,add_zero,zero_smul] at ht
  exact odd_zero s hf hx (eq_neg_of_add_eq_zero_right ht) hv

include s in
theorem first (ha : Physical.Sample ν K₀) (hf : Full K₀ Δ) :
    Low.dim Q Δ Δ ≤ 3 := by
  let f : Fin 3 → Hall K₀ Δ := Fin.cons (vacuum K₀ Δ) (state K₀ Δ)
  let L := (Cut.probe f).toLinearMap.comp (low Q Δ Δ).subtype
  have hi : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    apply Subtype.ext
    refine zero s ha hf x.property ?_ ?_
    · rw [real_inner_comm]
      exact congrFun hx 0
    intro i
    rw [real_inner_comm]
    exact congrFun hx i.succ
  simpa only [Low.dim,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hi

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
