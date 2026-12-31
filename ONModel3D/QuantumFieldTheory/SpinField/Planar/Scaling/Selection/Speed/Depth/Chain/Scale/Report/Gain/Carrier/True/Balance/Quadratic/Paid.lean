module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Ready
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose the exponential layer rate before the polynomial distance
weight. Increasing that weight only decreases the allowed distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter Reference
open Real (exp log)
open scoped Classical Topology

variable {P : Precision} {s N n I k m a : ℕ} {x y e R d D c C T : ℝ}

open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (loss)

variable {κ M L : ℝ}

variable {w h : ℝ} {l : ℕ}

structure Paid (P : Precision) (κ y d D c C w T L e : ℝ) (a m k I s N l : ℕ) : Prop where
  ready : Ready P κ y d D c C a m k I s N l
  small : y ≤ 1
  cap : L*(1+(N:ℝ))^3 ≤ P.H
  raw : T*(1-exp (-w))⁻¹*exp (-(w*N)) ≤ P.err 1
  shift : flowCost d (2*D)*(1-exp (-d))⁻¹*exp (-(d*N)) ≤ P.err 1
  primitive : 2*exp (e*s)*P.H^3 + pathCost e N (P.H^33) + 2*D ≤ P.H^41
  total : T+flowCost e (P.H^41) ≤ y^(-(1:ℝ))
  unit : P.H^41*exp e*(1-exp (-(e/2)))⁻¹ ≤ y^(-(1:ℝ))
  accuracy : P.err 89 ≤ y^((63:ℝ)/32)

structure Radii (R d c w e : ℝ) (I k : ℕ) : Prop where
  one : 1 ≤ R
  tail : 8192*I ≤ d*R
  first : 8192 ≤ d*R
  base : 8192 ≤ (d/k)*R
  observed : 8192 ≤ (c/k)*R
  raw : 8192 ≤ w*R
  growth : e*(128*(R+1)) ≤ 1

theorem radii (I : ℕ) (hk : 0 < k) (hd : 0 < d) (hc : 0 < c) (hw : 0 < w) :
    ∃ R e : ℝ, 0 < e ∧ e ≤ d ∧ e ≤ w ∧ Radii R d c w e I k := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hR : ∀ᶠ R : ℝ in atTop,
      1 ≤ R ∧ 8192*I ≤ d*R ∧ 8192 ≤ d*R ∧ 8192 ≤ (d/k)*R ∧
      8192 ≤ (c/k)*R ∧ 8192 ≤ w*R := by
    have hu (z : ℝ) (hz : 0 < z) (B : ℝ) : ∀ᶠ R : ℝ in atTop, B ≤ z*R := by
      filter_upwards [eventually_ge_atTop (B/z)] with R h
      exact (div_le_iff₀' hz).mp h
    exact (eventually_ge_atTop _).and ((hu d hd _).and ((hu d hd _).and
      ((hu _ (div_pos hd hk') _).and ((hu _ (div_pos hc hk') _).and (hu w hw _)))))
  obtain ⟨R,hR,h₁,h₂,h₃,h₄,h₅⟩ := hR.exists
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hz : 0 < 128*(R+1) := by positivity
  refine ⟨R,min (min d w) (1/(128*(R+1))),by positivity,
    (min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),
    hR,h₁,h₂,h₃,h₄,h₅,?_⟩
  exact (le_div_iff₀ hz).mp (min_le_right _ _)

theorem Paid.price (hx : 256 ≤ x) (hs : R*x ≤ N) (hd : 0 < d)
    (hr : 8192 ≤ d*R) (hM : M ≤ exp x) :
    M*exp (-(d*N)) ≤ (exponential hx).err 1 := by
  rw [Precision.err,pow_one]
  exact mul_le_mul hM (exponential_small hx hs hd hr) (Real.exp_pos _).le (Real.exp_pos _).le

theorem Radii.ready (hr : Radii R d c w e I k)
    (hk : 2 ≤ k) (hi : 8193*k ≤ I) (hd : 0 < d) (hc : 0 < c)
    (hx : 256 ≤ x) (hD : D ≤ exp x) (hC : 1+C ≤ exp x) (hl : (l:ℝ) ≤ exp x)
    (hu : WindowBound (exponential hx) κ (exp (-(4096*x))) a m (128*logRadius R x)) :
    Ready (exponential hx) κ (exp (-(4096*x))) d D c C a m k I (logRadius R x)
      (128*logRadius R x) l := by
  have hs := logRadius_lower R x
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h₁ : 32 ≤ logRadius R x := by
    have h₂ := le_mul_of_one_le_left (by linarith only [hx] : 0 ≤ x) hr.one
    exact_mod_cast (by linarith only [hs,hx,h₂] : (32:ℝ) ≤ logRadius R x)
  exact ⟨⟨hk,hi,hd,hD,exponential_decay hx hs hd hr.tail⟩,hu,h₁,by omega,le_rfl,hl,hC,
    exponential_small hx hs (div_pos hd hk₀) hr.base,
    exponential_small hx hs (div_pos hc hk₀) hr.observed⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
