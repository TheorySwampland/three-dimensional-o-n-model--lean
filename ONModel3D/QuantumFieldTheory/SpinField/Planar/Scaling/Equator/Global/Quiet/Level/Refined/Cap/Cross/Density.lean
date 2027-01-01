module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cross.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Generate
import Mathlib.Tactic.LinearCombination

/-! All matched vectors determine the magnetic part of a row by two vacuum perturbations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cross


open UniqueCFT.Modular
open Quarter (Pairs test)
open scoped Real ComplexConjugate InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y z a : H} {B : VonNeumannAlgebra H} {K : Submodule ℂ H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {A : H →L[ℂ] H}

open Critical
open Level.Even.Sign (antipode)

theorem Fixed.leg {w : H} (h : Fixed u v K w) (hΩ : ‖Ω‖ = 1) (hK : Ω ∈ K)
    (hL : Leg u v x a) (ha : a ∈ K) (hb : polar (standard u v) a ∈ K)
    (hp : Matches u v K x) :
    ⟪w,a⟫_ℂ = 0 := by
  obtain ⟨z,hz,hp⟩ := hp
  have ho : Pairs u v Ω Ω 1 := fun Y hy => by
    rw [Complex.ofReal_one,one_mul]
    exact Quarter.vacuum_pair u v hy
  have h₁ := h _ _ ho hΩ hK
  have h₂ := h.all hp hz
  have he (r : ℂ) := h.all (perturb hL hp r)
    (K.add_mem (K.add_mem (K.add_mem hK (K.smul_mem r ha)) (K.smul_mem _ hb)) (K.smul_mem _ hz))
  simp only [inner_add_right,inner_smul_right,h₁,h₂,mul_zero,add_zero,zero_add] at he
  have hi := he Complex.I
  have hj := he 1
  rw [Complex.conj_I] at hi
  rw [map_one,one_mul,one_mul] at hj
  have hh : (2:ℂ)*Complex.I*⟪w,a⟫_ℂ = 0 := by
    linear_combination hi + Complex.I * hj
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)

open Cap.Scalar (Test Chart generators generated)
open UniqueCFT.Geometry.Wedge (Motion)

variable {Q : FieldLaw 2} {c Δ : ℝ} {k : Keeps Q antipode} {d : Scalar.Law Q c Δ}
    {U : Motion H} {S : Set H}

def Full (g : Chart B Ω U S d k) : Prop :=
  ∀ a : Test Q c, ∀ ha : a.Good (π/2),
    Matches g.cyclic g.dual (generated S) (g.embed (a.turn d.tilts ha).wave)

theorem complete {w : H} (g : Chart B Ω U S d k) (h : Full g)
    (hΩ : ‖Ω‖ = 1) (hK : Ω ∈ generated S)
    (hr : ∀ x ∈ S, polar (standard g.cyclic g.dual) x ∈ generated S)
    (hf : Fixed g.cyclic g.dual (generated S) w) :
    ∀ x ∈ generated S, ⟪w,x⟫_ℂ = 0 := by
  let L := ContinuousLinearMap.id ℂ H
  let D := (innerSL ℂ w).ker
  have hd : IsClosed (D : Set H) := (innerSL ℂ w).isClosed_ker
  have hh : ∀ x ∈ generators g.embed c, L x ∈ D := by
    refine Scalar.generate (c := c) d.conformal g.angular hd L ?_
    intro a ha
    change ⟪w,g.embed a.wave⟫_ℂ = 0
    refine hf.leg hΩ hK ?_ (Scalar.basic (g.image a)) (hr _ (g.image a)) (h a ha)
    intro A hA
    rw [Scalar.quarter a g.angular hA ha,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  rw [g.sector] at hh
  exact fun _ hx => Scalar.map_generated L hd hh hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cross
end
