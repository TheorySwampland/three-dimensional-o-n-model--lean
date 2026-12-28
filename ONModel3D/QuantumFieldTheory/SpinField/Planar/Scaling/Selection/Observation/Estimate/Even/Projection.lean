module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Family.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Remote
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Distant scalar insertion against a local observable in the original free state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even

open MeasureTheory Filter
open NonGaussian (betaChi)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {X Y : Observable} {l r k : ℕ} {x : Site} {C q : ℝ}

open Infinity (reduced)

/-- The centered internally invariant component is the only part of an
arbitrary local reading paired with a centered scalar insertion. -/
theorem reduced_identity (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsScalarProbe X) (h₀ : (∫ σ, X σ ∂ν.toMeasure) = 0)
    (hY : IsBoundedObservable Y) (x : Site) :
    (∫ σ, shift x X σ * Y σ ∂ν.toMeasure) = pairing ν (reduced ν Y) (shift x X) := by
  have hS := Infinity.shift_scalar x hX
  have hm := (Displacement.shift_mean hν hX.bounded.1 x).trans h₀
  have hs : (∫ σ, shift x X σ * Y σ ∂ν.toMeasure) =
      pairing ν Y (shift x X) := by simp only [pairing,mul_comm]
  rw [hs,Infinity.pairing_average hν hY hS]
  simp only [pairing,reduced,Mesh.Grid.centered,sub_mul]
  rw [integral_sub ((hY.internalAverage.mul hS.bounded).integrable ν)
    ((hS.bounded.integrable ν).const_mul _),integral_const_mul,hm,mul_zero,sub_zero]

/-- The cost of projecting and centering the spectator is paid at its
initial free wall. The remaining prediction gains a strict power. -/
theorem prediction_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ {l r : ℕ} {Y : Observable}, 2 ≤ l → l ≤ r →
      IsBoundedObservable Y → DependsOn Y (box l : Set Site) →
      prediction (reduced ν Y) r ≤ C * ((l:ℝ)/r)^(1+ε) * prediction Y l := by
  obtain ⟨q,C,k,hq,hC,hk,h⟩ := Infinity.gain hν Current.bounded_twist
  obtain ⟨B,hB,hb⟩ := uniform_gain Current.bounded_twist (zero_lt_one.trans hq) hC hk h
  obtain ⟨D,hD,hd⟩ := Compact.productControl hν Current.bounded_twist
  refine ⟨q-1,B*(1+D),sub_pos.mpr hq,by positivity,?_⟩
  intro l r Y hl hr hY hy
  have hI : IsCylinderProbe Y := ⟨hY,l,hy⟩
  have he := hb hl hr (Infinity.reduced_bounded ν hY) (Infinity.reduced_support ν hy)
    (Infinity.reduced_invariant ν hI) (Infinity.reduced_mean ν hY)
  rw [show 1 + (q-1) = q by ring]
  exact he.trans ((mul_le_mul_of_nonneg_left (Infinity.reduced_price hd hD hl hY hy)
    (by positivity : 0 ≤ B * ((l:ℝ)/r)^q)).trans_eq (by ring))

/-- The insertion is internally invariant. No color or parity
hypothesis is needed for the spectator, which may be a product of spins. -/
theorem pairing_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ {l r : ℕ} {x : Site} {X Y : Observable},
      2 ≤ l → l ≤ r → 20*(r:ℝ) < ‖x‖ →
      IsScalarProbe X → DependsOn X (box r : Set Site) →
      (∫ σ, X σ ∂ν.toMeasure) = 0 →
      IsBoundedObservable Y → DependsOn Y (box l : Set Site) →
      |∫ σ, shift x X σ * Y σ ∂ν.toMeasure| ≤
        C * ((l:ℝ)/r)^(1+ε) * prediction X r * prediction Y l := by
  obtain ⟨ε,C,hε,hC,h⟩ := prediction_bound hν
  obtain ⟨D,hD,hd⟩ := Compact.productControl hν Current.bounded_twist
  refine ⟨ε,D^2*C,hε,by positivity,?_⟩
  intro l r x X Y hl hr hx hX hX' h₀ hY hY'
  rw [reduced_identity hν hX h₀ hY]
  exact (Infinity.two_box hd (hl.trans hr) (by linarith only [hx] :
      10*((r:ℝ)+r) < ‖x‖) (Infinity.reduced_bounded ν hY) hX.bounded
    (Infinity.reduced_support ν (dependsOn_box_mono hr hY')) hX'
    (h hl hr hY hY') (le_refl _)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even
