module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Single
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! A single high-order ratio experiment already fixes the axial
profile and all lower separated moments under dilation. Orders in
an arbitrary unbounded set suffice for the complete field law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin

open Critical Critical.Interaction Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Equator.Rigid.Sparse (Agree)
open Infrared (zoom)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C r t : ℝ} {m n : ℕ}
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hP : P ∈ family S)

include hS hg hη hc hC hP

theorem Trial.multiplicative (h : Trial S P m) (hm : 2 ≤ m) (hr : 0 < r) (ht : 0 < t) :
    profile P (r*t) = profile P r * profile P t := by
  have hp := (hg.orbit hη hc hC hS hP).strict.positive
  have hu : profile P 1 = 1 := by
    obtain ⟨_,_,_,ha⟩ := hP
    exact ha.profile_one hS hg hη hc
  by_cases hne : t = 1
  · rw [hne,hu,mul_one,mul_one]
  have h₁ := direct hS hP ht one_pos
  rw [one_smul,one_mul] at h₁
  have h₂ := exchanged hS hP t one_pos
  rw [one_smul,hu,one_pow] at h₂
  have hh := (h.inverts hS hP hp).all hS hP hr
  have hx := hh.exchange hS hg hη hc hC hP (by omega) hr
  have he := hx.restrict hS hP hp hr hm (line t) 0 1 (injective_line ht hne) (away_line ht)
  rw [show flip (0 : Fin 2) 1 = switch from rfl,direct hS hP ht hr,exchanged hS hP t hr,
    h₁,h₂,mul_one,mul_comm (profile P t ^ 2),← mul_pow] at he
  exact (sq_eq_sq₀ (hp _ (mul_pos hr ht)).le (mul_pos (hp _ hr) (hp _ ht)).le).mp he

theorem Trial.agree (h : Trial S P m) (hm : 2 ≤ m) (hr : 0 < r) (hn : n ≤ m) :
    Agree (Equator.Magnetic.kernel P) (Equator.Magnetic.kernel (zoom P (profile P) r)) (n+n) := by
  have hp := (hg.orbit hη hc hC hS hP).strict.positive
  have hQ := hg.zoom_mem hη hc hC hS hP hr
  have ht := (h.inverts hS hP hp).all hS hP hr
  have hd (x y : Point 2) (hx : x ≠ y) :
      pair P (r • x) (r • y) = profile P r * pair P x y := by
    have he : Interaction.radius (r • (x-y)) = r * Interaction.radius (x-y) :=
      Stress.Geometry.radius_smul hr.le _
    rw [pair_eq hS hP ((smul_right_injective _ hr.ne').ne hx),pair_eq hS hP hx,← smul_sub,he]
    exact h.multiplicative hS hg hη hc hC hP hm hr (Collision.radius_pos (sub_ne_zero.mpr hx))
  obtain ⟨_,_,_,_,hk⟩ := Sparse.reconstructs hS hP
  obtain ⟨_,_,_,_,hl⟩ := Sparse.reconstructs hS hQ
  obtain ⟨_,_,_,ha⟩ := hP
  have hb := ha.dilate hS hg hη hc hr (hp r hr)
  have he : Sparse.Read (Equator.Magnetic.kernel P)
      (Equator.Magnetic.kernel (zoom P (profile P) r)) m 1 := by
    obtain ⟨W,hw,h⟩ := h
    refine ⟨W,hw,fun Y hy => ?_⟩
    have hi := hw.1 Y hy
    have hd' : product (zoom P (profile P) r) Y = product P Y := by
      refine Finset.prod_congr rfl fun i _ => ?_
      exact mul_left_cancel₀ (hp r hr).ne'
        ((pair_scale ha hS hr (hp r hr) hb (different hi i)).symm.trans (hd _ _ (different hi i)))
    have hu := (ht Y hi (h Y hy).1).symm.trans (ratio_scale ha hS hr (hp r hr) hb hi)
    rw [ratio,ratio,hd'] at hu
    rw [channel_eq,channel_eq,one_mul]
    exact (div_left_inj₀ (positive hS ⟨_,_,_,ha⟩ hp hi).ne').mp hu
  have hu := he.multiple hk hl (Sparse.tracks hS ha) (Sparse.tracks hS hb)
  exact Sparse.descend hS hg hη hc ⟨_,_,_,ha⟩ hQ hn fun l x hx => (hu l x hx).trans (one_mul _)

theorem fixed_of_high (h : ∃ᶠ m in atTop, Trial S P m) (t : ℝ) : action t P = P := by
  symm
  apply Integral.Same.eq _ hS hg hη hc hC hP (hg.action_mem hη hc hC hS hP t)
  rintro _ _ ⟨n,rfl⟩
  obtain ⟨m,hm,hk⟩ := (h.and_eventually (eventually_ge_atTop (max 2 n))).exists
  exact hm.agree hS hg hη hc hC hP (by omega) (Real.exp_pos t) (by omega)

theorem conformal_of_high (h : ∃ᶠ m in atTop, Trial S P m) :
    Scales P (axisDimension P) ∧ 1/2 < axisDimension P ∧ axisDimension P < 3/4 ∧
    Conformal (componentKernel P) (axisDimension P) := by
  have ho := hg.orbit hη hc hC hS hP
  have hf := fixed_of_high hS hg hη hc hC hP h
  have hs := hg.scales_of_fixed hη hc hC hS hP hf
  have hY : P ∈ Infrared.cluster P (profile P) := by
    refine ⟨fun i : ℕ => Real.exp i,Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop,
      tendsto_const_nhds.congr fun i => (hf i).symm⟩
  obtain ⟨_,_,hl⟩ := ho.realize hY
  obtain ⟨hlo,hhi⟩ := ho.dimension hl hs
  let V : Set (Point 2) := {0}ᶜ
  have hopen : IsOpen V := isClosed_singleton.isOpen_compl
  have hn : V.Nonempty := ⟨axisPoint 1,axis_ne one_pos⟩
  have hz : 0 ∉ V := fun h => h rfl
  have ht : Reconstruction.Sparse S P V := by
    intro k
    obtain ⟨m,hm,hk⟩ := (h.and_eventually (eventually_ge_atTop k)).exists
    have hp := ho.strict.positive
    exact ⟨m,hk,fun X hi hx =>
      (hm.inverts hS hP hp).test hS hP hp hi (fun i he => hz (he ▸ hx i))⟩
  obtain ⟨_,_,_,ha⟩ := hP
  exact ⟨hs,hlo,hhi,ha.conformal_of_sparse_patch hS hs (by linarith only [hlo]) hopen hn hz ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin
