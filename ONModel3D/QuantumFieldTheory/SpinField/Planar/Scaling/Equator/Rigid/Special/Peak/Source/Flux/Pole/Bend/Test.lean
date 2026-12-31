module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Bend.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each radial layer gives admissible generator tests at a
positive height. Together they determine any continuous real
functional of the output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open Filter Set
open Equator.Peak.Wall.Width (output)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open WallFilter (Levels layer)
open WallFilter.Ray (lower raise bend)
open WallFilter.Cone (Rate dual fall)
open scoped Topology InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {R e : ℝ} (hh : Heats J l p) (hs : Levels (unitRadial J l p))
local notation "Q" => unitRadial J l p
local notation "P" => WallFilter.Ray.plane J l p
local notation "F" => fall J l p
local notation "U" => WallFilter.Cone.rise J l p
local notation "E" => WallFilter.Cone.energy J p
local notation "D" => WallFilter.Cone.drive J l p
local notation "W" => bend J l p 1

open WallFilter.Ray (plane_apply heat_layer push_dilate)
open WallFilter.Cone (Branch layer_core)
include hh

omit [CompleteSpace H] in
theorem prepared (hR : 0 < R) (hx : x ∈ layer Q e) :
    ∃ c > (0:ℝ), ∃ y : H, P R x = p (R/2) (p (R/4) (J.push (p c) y)) := by
  let u := Real.log (2*(R/4))
  let z := ((R^(-e))⁻¹ * (R/4)^(-e)) • x
  refine ⟨Real.exp (-u) * 1,by positivity,l u z,?_⟩
  have h := heat_layer hh hx (by positivity : 0 < R/4) (by positivity : 0 ≤ R/2 + R/4)
  rw [show R/4 + (R/2+R/4) = R by ring,ContinuousLinearMap.map_smul_of_tower] at h
  rw [← hh.down _ zero_le_one,← hh.add _ _ (by positivity) (by positivity)]
  change P R x = p (R/2 + R/4) (P (R/4) z)
  rw [show z = ((R^(-e))⁻¹ * (R/4)^(-e)) • x from rfl,
    ContinuousLinearMap.map_smul_of_tower,ContinuousLinearMap.map_smul_of_tower,
    mul_smul,plane_apply,plane_apply,h,inv_smul_smul₀ (Real.rpow_pos_of_pos hR _).ne']

include hs in
theorem total (R : ℝ) (L : H →L[ℝ] ℝ) (h : ∀ e, ∀ x ∈ layer Q e, L (P R x) = 0) :
    ∀ x, L x = 0 := by
  let v := (InnerProductSpace.toDual ℝ H).symm L
  let A := l (Real.log (2*R))
  let w := A.symm v
  have hv (x : H) : ⟪v,x⟫_ℝ = L x := InnerProductSpace.toDual_symm_apply
  have hz : J.push (p 1) w = 0 := by
    refine WallFilter.Ray.eq_of_layer_test hs fun e x hx => ?_
    have h' := h e x hx
    rw [← hv,real_inner_comm,real_inner_eq_re_inner ℂ,plane_apply,output] at h'
    rw [inner_zero_right,real_inner_eq_re_inner ℂ,hh.push_symmetric zero_le_one,
      ← A.inner_map_map (J.push (p 1) x) w,show A w = v from A.apply_symm_apply _]
    exact h'
  have hw : w = 0 := by
    apply Equator.Peak.Wall.Width.output_injective hh R
    rw [output,output,hz,map_zero,map_zero,map_zero]
  have he : v = 0 := by
    rw [← show A w = v from A.apply_symm_apply _,hw,map_zero]
  intro x
  rw [← hv,he,inner_zero_left]

include hs in
theorem plane_pair (hp : Branch p) {a : ℝ} (hx : x ∈ layer Q a) (hy : y ∈ layer Q e)
    (R : ℝ) :
    ⟪P R x,P R (tangent J l p y)⟫_ℂ = ⟪W (F x),W y⟫_ℂ := by
  rw [← pair_bend hh hs hp (layer_core hx) (layer_core hy)]
  simp only [plane_apply,output,WallFilter.Ray.bend_apply,LinearIsometryEquiv.inner_map_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
