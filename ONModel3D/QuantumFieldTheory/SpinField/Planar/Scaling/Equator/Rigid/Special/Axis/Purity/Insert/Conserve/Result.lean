module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Conserve.Temporal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Conserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two spatial quotients converge to spatial derivatives. Together
with the time derivative they give a zero divergence on smooth vectors,
and hence conservation on the entire physical space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Recovery.Plane.Cone.Physical (translation)
open Equator.Rigid.Special.Radial (arrow plane_clock plane_commute plane_symm)
open Conserve (slope_pair)
open scoped ContDiff
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (X : Column g)

local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "κ" => (fun a : ℝ => time hν (nested_le U hW) g.tends ((a:ℂ)*Complex.I))
local notation "R" => Radial.travel (translation hν hW g.tends)
local notation "hR" => Radial.travel_shift (translation hν hW g.tends)

namespace Column

variable {a : ℝ}

private theorem heated_regular {x : H} (ha : 0 < a) (hx : Conserve.Regular R x) : Conserve.Regular R (κ a x) := by
  have h : (fun p => R p (κ a x)) = (κ a) ∘ (fun p => R p x) :=
    funext fun p => (plane_commute hν hW g.tends a ha.le p x).symm
  rw [Conserve.Regular,h]
  exact ((κ a).restrictScalars ℝ).contDiff.comp hx

set_option maxHeartbeats 1000000 in
theorem spatial {x y : H} (ha : 0 < a) (hx : Conserve.Regular R x) (hy : Conserve.Regular R y) {k : Fin 3} (hk : k ≠ 0) :
    Tendsto (X.quotient hW a x y k) (𝓝[>] 0) (𝓝 (-Complex.I * X.differential hW a x y k)) := by
  let u (v : H) (s : ℝ) := R (-(s • arrow k)) (κ a v)
  have hI : -Complex.I * phase k = 1 := by
    rw [phase,ite_eq_right hk,neg_mul,Complex.I_mul_I,neg_neg]
  have hd : HasDerivAt (fun s => ⟪u x s,X.value hW k a a (u y s)⟫_ℂ)
      (-Complex.I * X.differential hW a x y k) 0 := by
    simpa only [u,← mul_assoc,hI,one_mul] using (X.direction hW ha hx hy k).const_mul (-Complex.I)
  have hu {v : H} (hv : Conserve.Regular R v) : DifferentiableAt ℝ (u v) 0 := by
    have hc : ContDiff ℝ ∞ (fun s : ℝ => s • arrow k) := contDiff_id.smul contDiff_const
    exact (((heated_regular (g := g) hW ha hv).back.comp hc).differentiable (by simp)) 0
  refine (slope_pair X.templates.size.1 (X.base_limit hW ha k) (hu hx) (hu hy) hd).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < a/128 by positivity)] with e he
  have hw := mul_pos X.templates.size.1 he.1
  have hs := g.aligned_space hW hk hw (show 0 < 5*e by linarith only [he.1])
    (show 16*(5*e) < a by linarith only [he.1,he.2]) (X.clean k he.1 (by linarith only [he.1]))
    (X.moved_clean he.1 (by linarith only [he.1]) k) (κ a x) (κ a y)
  have h₀ (v : H) : u v 0 = κ a v := by
    dsimp only [u]
    rw [zero_smul,neg_zero,(hR).zero]
    rfl
  change (X.step*e)⁻¹ • (⟪u x (X.step*e),X.base hW a e k (u y (X.step*e))⟫_ℂ -
    ⟪u x 0,X.base hW a e k (u y 0)⟫_ℂ) = _
  rw [h₀,h₀,quotient,moved,hs]
  rfl

set_option maxHeartbeats 1000000 in
theorem balanced (ha : 0 < a) :
    Conserve.Balanced R (fun k => (germ hW X).op k (a+a) (a+a)) := by
  intro x y hx hy
  have h (k : Fin 3) : Tendsto (X.quotient hW a x y k) (𝓝[>] 0)
      (𝓝 (-Complex.I * X.differential hW a x y k)) := by
    by_cases hk : k = 0
    · subst k
      exact X.temporal hW ha hx hy
    exact X.spatial hW ha hx hy hk
  have he := tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun k _ => h k)
    (X.tested hW ha (κ a x) (κ a y))
  rw [← Finset.mul_sum] at he
  exact (mul_eq_zero.mp he).resolve_left (by simp)

end Column

/-- The physical energy and momentum densities satisfy the conservation law. -/
theorem germ_conserved :
    (germ hW X).Conserved hR (plane_commute hν hW g.tends) := by
  intro φ a ha
  have h := (X.balanced hW (half_pos ha)).smeared_zero hR φ
  rw [add_halves] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
