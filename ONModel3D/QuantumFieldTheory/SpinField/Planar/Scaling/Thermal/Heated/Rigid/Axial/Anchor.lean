module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Line

/-! The same collinear pole detects the primary and the first
descendant. Their two pairings with an inserted thermal state
cannot have the same ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step pole
open Stress.Fusion.Odd hiding site
open Dose.Leg
open Dose.Leg.Insert (site site_ne site_inside site_radius buffer prepare)
open Dose.Neutral.Dipole (base Profile)
open Dose.Neutral.Angular (step)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ d e c t : ℝ}
    {i j k : Fin 3} {x y z : Magnetic K Δ}


open Dose.Neutral.Angular (response)

def Signature (i : Fin 3) (x : Magnetic K Δ) (d c : ℝ) : Prop :=
  ∀ (b : Bool) (t : ℝ), 0 < t → t < 1/4 →
    ⟪x,Dose.Leg.normalized (magneticExtension K) Δ Δ t
      (pole K Δ (signed b (site i)))⟫_ℝ =
      response c (d-2*Δ) (signed b (Buffer.shrink*t))

theorem plain (h : Geometry K Δ) (i : Fin 3) : Signature i (pole K Δ (site i)) 0 1 := by
  intro b t ht hu
  have ht' : UnitRadius t := ⟨ht,hu.le.trans (by norm_num)⟩
  have hh := h.pair_read (site_ne i) (site_inside i) ht' b
  rw [site_radius,show (1/2:ℝ)^2 = Buffer.shrink by norm_num [Buffer.shrink]] at hh
  rw [Dose.Neutral.Angular.response,one_mul,zero_sub]
  exact hh

private theorem separate (h : Geometry K Δ) (x : Magnetic K Δ) (hij : i ≠ j)
    (b : Bool) (ht : 0 < t) :
    ⟪x,Dose.Leg.normalized (magneticExtension K) Δ Δ t (mean j (pole K Δ (site i)))⟫_ℝ +
      signed b (t * ⟪x,Dose.Leg.normalized (magneticExtension K) Δ (Δ+1) t
        (deviation j (pole K Δ (site i)))⟫_ℝ) =
    ⟪x,Dose.Leg.normalized (magneticExtension K) Δ Δ t (pole K Δ (signed b (site i)))⟫_ℝ := by
  have he : t * (t^(Δ+1))⁻¹ = (t^Δ)⁻¹ := by
    rw [Real.rpow_add ht,Real.rpow_one,mul_inv,mul_left_comm,mul_inv_cancel₀ ht.ne',mul_one]
  simp only [Dose.Leg.normalized,smul_apply,real_inner_smul_right]
  rw [← mul_assoc t,he]
  simp only [real_inner_smul_right,
    mean,deviation,Insert.flip_site h,ite_eq_right hij.symm,map_smul,map_add,map_sub,
    inner_add_right,inner_sub_right]
  cases b <;> simp [signed] <;> ring

theorem Line.anchor (L : Line K Δ i) (hij : i ≠ j) (hx : Signature i x d c) :
    ⟪mean j (pole K Δ (site i)),Magnet.state K Δ 0⟫_ℝ * ⟪x,Magnet.state K Δ 0⟫_ℝ = c ∧
    4 * (⟪deviation j (pole K Δ (site i)),L.v⟫_ℝ * ⟪x,L.v⟫_ℝ) = -(d-2*Δ)*c := by
  have h := L.geometry
  have hp := pole_real (K := K) (Δ := Δ) (site_ne i) (site_inside i)
  have he := (Dose.Leg.limit h.conformal h.bounded (h.eigen 0) L.pos.le
    (L.center (h.mean_mem hp j))).comp Insert.buffer_limit
  have ho := (Dose.Leg.limit h.conformal h.bounded L.eigen
    (by linarith only [L.pos]) (L.leading (point_deviation h hij))).comp Insert.buffer_limit
  have he' := (tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) he
  have ho' := (tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) ho
  rw [real_inner_smul_right] at he' ho'
  refine Insert.extract he' ho' ?_
  filter_upwards [Insert.buffer_small] with n hn
  have ht (b : Bool) := (separate h x hij b hn.1).trans (hx b _ hn.1 hn.2)
  have hs : Buffer.shrink * buffer n = step n := by unfold Buffer.shrink buffer; ring
  simp only [hs] at ht
  exact ⟨ht true,ht false⟩

private theorem scalar {a b t u v w : ℝ} (he : 0 < e) (hc : c ≠ 0)
    (h₁ : a*t = 1) (h₂ : 4*(b*u) = -(0-2*Δ)*1)
    (h₃ : a*v = c) (h₄ : 4*(b*w) = -(e-2*Δ)*c) :
    t*w ≠ v*u := by
  intro hh
  apply mul_ne_zero he.ne' hc
  linear_combination -4*a*b*hh + 4*b*w*h₁ + h₄ - a*v*h₂ - 2*Δ*h₃

theorem Line.independent (L : Line K Δ i) (he : 0 < e) (hc : c ≠ 0)
    (hx : Signature i x e c) :
    ⟪pole K Δ (site i),Magnet.state K Δ 0⟫_ℝ * ⟪x,L.v⟫_ℝ ≠
      ⟪x,Magnet.state K Δ 0⟫_ℝ * ⟪pole K Δ (site i),L.v⟫_ℝ := by
  obtain ⟨ha,hb⟩ := L.anchor (pair_ne i).1 (plain L.geometry i)
  obtain ⟨hd,hf⟩ := L.anchor (pair_ne i).1 hx
  exact scalar he hc ha hb hd hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial
end
