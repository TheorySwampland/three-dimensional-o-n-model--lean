module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.First
import Mathlib.Tactic

/-! The conditional weights have a polynomial exponent up to an additive common term. Its rotation derivative is the local score. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
open FixedCenter.Large.Sign (flip unit)
open Sign (axis action interaction)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h : ℝ} {p : Site →+ T} {c : Fin N}

open LayerBridge.Capacity (Changes)
open FixedCenter.Large.Projection (Poly ev ev_add ev_neg ev_C ev_X ev_mul changes_ev)
open FixedCenter.Large.Sign (load energy hidden hiddenPoly loadPoly rot_hiddenPoly rot_loadPoly
  ev_hiddenPoly ev_loadPoly)

def coupling (β : ℝ) (p : Site →+ T) (ε : T → ℤˣ) (i j : T) :=
  edge β p i j * (bit i ε * bit j ε)

def potential (N : ℕ+) (β : ℝ) (p : Site →+ T) (h : ℝ) (ε : T → ℤˣ) : Poly T N :=
  hiddenPoly 0 (coupling β p ε) + loadPoly 0 (fun i => h * bit i ε)

def shift (β : ℝ) (p : Site →+ T) (σ : T → Spin N) :=
  (∑ i, interaction β p i i * (axis σ i)^2) / 2 + Sign.remainder β p σ

omit [Fintype T] in
theorem coupling_symm (β : ℝ) (p : Site →+ T) (ε : T → ℤˣ) (i j : T) :
    coupling β p ε i j = coupling β p ε j i := by
  rw [coupling, coupling, edge_symm β p i j, mul_comm (bit i ε)]

theorem action_potential (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) (ε : T → ℤˣ) :
    action β p h (flip 0 ε σ) = ev (potential N β p h ε) σ + shift β p σ := by
  have he : energy (edge β p) (axis (flip 0 ε σ)) =
      energy (coupling β p ε) (hidden 0 σ) := by
    rw [energy, energy]
    refine congrArg (· / (2:ℝ)) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    rw [axis_flip,axis_flip,coupling]
    unfold FixedCenter.Large.Sign.hidden axis
    ring
  have hl : load (fun _ => h) (axis (flip 0 ε σ)) =
      load (fun i => h * bit i ε) (hidden 0 σ) := by
    rw [load,load]
    exact sum_congr rfl fun i _ => by rw [axis_flip, ← mul_assoc]; rfl
  rw [action_flip, diagonal, he,hl, potential,ev_add, ev_hiddenPoly, ev_loadPoly,shift]
  simp only [axis_flip,mul_pow,bit_sq,one_mul]
  ring

theorem mean_potential (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N)
    (X : (T → ℤˣ) → ℝ) :
    mean (action β p h) σ X =
      (∑ ε, X ε * Real.exp (ev (potential N β p h ε) σ)) /
        ∑ ε, Real.exp (ev (potential N β p h ε) σ) := by
  simp only [mean,action_potential,Real.exp_add,← mul_assoc,← sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos _).ne'

theorem changes_potential (hc : c ≠ 0) (β : ℝ) (p : Site →+ T) (h : ℝ)
    (i : T) (ε : T → ℤˣ) :
    Changes 0 c (Pi.single i 1) (ev (potential N β p h ε))
      (fun σ => score β p h c i σ ε) := by
  have he (σ : T → Spin N) :
      load (coupling β p ε i) (hidden 0 σ) =
        bit i ε * ∑ j, edge β p i j * val j σ ε := by
    rw [load,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold coupling val FixedCenter.Large.Sign.hidden axis
    ring
  have hd := changes_ev hc.symm (Pi.single i 1) (potential N β p h ε)
  unfold potential at *
  rw [map_add,rot_hiddenPoly (coupling_symm β p ε) i hc, rot_loadPoly i hc] at hd
  intro t σ
  refine (hd t σ).congr_deriv ?_
  simp only [ev_add,ev_neg,ev_mul,ev_C,ev_X,ev_loadPoly,he,score,source]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
