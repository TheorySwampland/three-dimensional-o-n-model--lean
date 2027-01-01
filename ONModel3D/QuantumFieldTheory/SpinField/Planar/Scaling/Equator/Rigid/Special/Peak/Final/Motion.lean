module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Interior
import Mathlib.Tactic.Positivity

/-! The raw response and the differentiated chart can be
controlled on separate neighbourhoods and at different depths.
Only after both are fixed do we set the admissible window rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter Real Set Stress.Fixed
open Peak Peak.Curvature
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

theorem raise_price {H V P Q F : ℝ → ℝ → ℝ} {x C D : ℝ}
    (h : Exchange.Equation x C H V P Q F) (hd : C ≤ D) :
    Exchange.Equation x D H V P Q F :=
  ⟨h.deep,h.constant.trans hd,h.profile,h.velocity,h.mixed,h.time,h.curvature,
    fun t ht => Exchange.controlled_mono (h.bound t ht) hd,
    fun t ht a ha => (h.residual t ht a ha).trans (mul_le_mul_of_nonneg_right hd (exp_pos _).le)⟩

namespace Scene

variable (s : Scene hν hS hp) (r : Rates)

def RawBound (γ : ℝ) : Prop :=
  ∃ U : Set (FieldLaw 2), IsOpen U ∧ s.F ⊆ U ∧
    ∃ C ≥ (1:ℝ), ∃ N : ℝ, ∃ η > (0:ℝ), ∀ z : Sample, s.Valid z →
      (∀ t ∈ Icc z.L z.R, series ν S p t ∈ U) → N ≤ z.depth → z.ν ≤ η →
      ∀ t ∈ Ioc (0:ℝ) 1,
        let x := γ*s.depth z.L z.R z.j
        Peak.Curvature.Raw C x (s.size z^2) (exp (-(4*x))) (s.diff r z.L z.R z.j t)

def ExchangeAt (A : s.Chart) (C : ℝ) (z : Sample) : Prop :=
  let x := A.γ * s.depth z.L z.R z.j
  let y := A.γ * s.depth z.L z.R (z.j+1)
  let next := A.profile z.L z.R (z.j+1)
  ∃ H V P Q, Exchange.Equation x C H V P Q (s.diff r z.L z.R z.j) ∧
    H 0 = A.profile z.L z.R z.j ∧ Controlled C x (H 1) ∧ ContinuousOn next (Exchange.band y) ∧
    ∀ a ∈ Exchange.band (x/2), |H 1 a - next a| ≤ C * exp (-x)

theorem increase {s : Scene hν hS hp} {r : Rates} {A : s.Chart} {z : Sample} {C D : ℝ}
    (h : s.ExchangeAt r A C z) (hc : C ≤ D) : s.ExchangeAt r A D z := by
  obtain ⟨H,V,P,Q,he,h₀,h₁,hn,hh⟩ := h
  exact ⟨H,V,P,Q,raise_price he hc,h₀,Exchange.controlled_mono h₁ hc,hn,
    fun _ ha => (hh _ ha).trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le)⟩

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
