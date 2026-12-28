module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Geometry
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Passing from the lattice two-point readings to the residual system

The ordinary two-point readings supply the analytic and positivity
conditions. The Ward identities determine the residual infinitesimal
translations and their commutators, including their covariance under
the original lattice mirrors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

open Critical NonGaussian QFTInfra.Foundation
open Critical.Interaction hiding radius

namespace Ward

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {G : Space → Form E} {D : Fin 3 → Module.End ℝ E}
    {x y : E} {z a : Space}

theorem physical_neg (D : Fin 3 → Module.End ℝ E) (u : Space) :
    physical D (-u) = -physical D u := by
  simp only [physical,PiLp.neg_apply,neg_smul]
  abel

namespace Flow

theorem differential (h : Flow A G D) (hz : z ≠ 0)
    (hd : DifferentiableAt ℝ (fun w => G w x y) z) (u : Space) :
    fderiv ℝ (fun w => G w x y) z u = G z (shift A u x + remainder A D u x) y := by
  rw [remainder,LinearMap.sub_apply,add_sub_cancel]
  exact (hd.hasFDerivAt.hasLineDerivAt u).unique (h.derivative _ hz u x y)

theorem mirror_physical (h : Flow A G D) {J : Module.End ℝ E}
    (hinv : ∀ x, J (J x) = x)
    (hr : ∀ z ≠ 0, ∀ x y, G (-(turn a z)) (J x) (J y) = G z x y)
    (u : Space) (x : E) :
    J (physical D u x) = -physical D (turn a u) (J x) := by
  have hh (z : Space) (hz : z ≠ 0) (y : E) :
      G z (physical D u x) y =
        G (-(turn a z)) (physical D (-(turn a u)) (J x)) (J y) := by
    have he : -(turn a z) ≠ 0 := neg_ne_zero.mpr ((turn a).map_ne_zero_iff.mpr hz)
    apply (h.derivative _ hz u x y).unique
    apply (h.derivative _ he (-(turn a u)) (J x) (J y)).congr_of_eventuallyEq
    filter_upwards [near hz u] with t ht
    have hw := hr _ ht x y
    rw [map_add,map_smul,neg_add] at hw
    simpa only [smul_neg] using hw.symm
  apply sub_eq_zero.mp
  apply h.separate
  intro z hz y
  have hz' : -(turn a z) ≠ 0 := neg_ne_zero.mpr ((turn a).map_ne_zero_iff.mpr hz)
  have he := hh _ hz' (J y)
  have h₂ : -(turn a (-(turn a z))) = z := by simp [turn]
  rw [← hr _ hz',h₂,hinv,physical_neg,LinearMap.neg_apply] at he
  rw [map_sub,LinearMap.sub_apply,he,sub_self]

theorem mirror (h : Flow A G D) {J : Module.End ℝ E}
    (hinv : ∀ x, J (J x) = x)
    (hr : ∀ z ≠ 0, ∀ x y, G (-(turn a z)) (J x) (J y) = G z x y)
    (hp : ∀ u x, J (shift A u x) = -shift A (turn a u) (J x)) (u : Space) (x : E) :
    J (remainder A D u x) = -remainder A D (turn a u) (J x) := by
  rw [remainder,remainder,LinearMap.sub_apply,map_sub,h.mirror_physical hinv hr,hp,
    LinearMap.sub_apply]
  abel

section Reading

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ω : Spacing → Spacing}
    {n : ℕ → ℕ} {P : Tower.System ν ω n E}
    {m : ℕ} {d : ℝ}

def raw (R : Tower.Readings P) (S : Tower.Symmetry P)
    {A : Action P.carrier} {D : Fin 3 → Module.End ℝ P.carrier}
    (h : Flow A R.G D) (hor : OrbitData A (P.quotient.space 3) S.J m d)
    (horient : ∀ i, ∀ x ∈ sector A (P.quotient.space 3) m d,
      S.orient i x ∈ sector A (P.quotient.space 3) m d)
    (hJ : ∀ a, Normal a → ∀ u x, S.J a (shift A u x) = -shift A (turn a u) (S.J a x))
    (hplus : ∀ i x, x ∈ P.quotient.space 3 → (D i - A.P i) x ∈ P.quotient.space 4) :
    Raw A (P.quotient.space 3) S.J P.quotient.plane m d where
  orbit := hor
  G := R.G
  L := remainder A D
  orient := S.orient
  last := S.orient_last
  oriented := horient
  plane i _ ht x _ := R.plane S i ht x x
  positive a ha x _ := R.positive S a ha x
  exchange := h.exchange
  reflect a ha z _ := R.reflect S a ha z
  stable v _ hx := h.stable hor.law v hx
  commute v i x _ := h.commuteT hor.law v i x
  mirror a ha v x _ := h.mirror (S.involution a ha)
    (fun z _ => R.reflect S a ha z) (hJ a ha) v x
  analytic x _ y _ _ hz := R.analytic x y hz
  derivative x _ y _ _ hz := h.differential hz (R.analytic x y hz).differentiableAt
  special _ hx _ hy _ hz := h.toTotal.translate (mem_isotype.mp hx).1 (mem_isotype.mp hy).1 hz
  tangent_symm _ hx _ hy _ hz :=
    h.toTotal.tangent_symm (mem_isotype.mp hx).1 (mem_isotype.mp hy).1 hz
  axial_skew x _ y _ _ hz := h.toTotal.axial_skew hz x y
  rough _ _ _ hx _ hy := by
    have hs : Sampled P.quotient R.G := fun x y _ hz _ _ hh => R.ordinary hz x y hh
    refine hs.rough R.twist R.growing (remainder_sum A D) ?_ hx.1 hy.1
    intro i x hx
    rw [remainder_basis]
    exact hplus i x hx

end Reading
end Flow
end Ward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
