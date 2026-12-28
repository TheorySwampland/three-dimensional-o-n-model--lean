module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Positive
import Mathlib.Tactic.Linarith

/-! A one-sided estimate near an ordered tuple of points on the
unit sphere suffices. Apply the estimate also at the inverted tuple,
then use the same exponent to cancel the two weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect

open Critical Critical.Interaction Collision Filter NonGaussian Threshold QFTInfra.Foundation
open FirstZero.Ball (Away)
open UniqueCFT.Kelvin (positions positions_twice)
open Stress.Fusion.Charge (signs)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {η : ℝ}
    {m : ℕ} {x : Config 2 (m+m)} {u : ℕ → ℕ} {K : Kernel 2} {Δ : ℝ}

def Bound (ν : State) (x : Config 2 (m+m)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, defect ν x j ≤ ε * (axial ν (j+1) / 2) ^ m

def Upper (ν : State) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ x : Config 2 (m+m), Function.Injective x ∧ Away x ∧ positions x = x ∧
    ∀ᶠ y in 𝓝 x, Bound ν y

theorem channel_limit (ha : Along (sites ν) (axisIndex ν) u K Δ)
    (hi : Function.Injective x) (hz : Away x) :
    Tendsto (fun i => channel (sites ν (u i)) (signs m m) (positions x) -
      FirstZero.Ball.weight (axisIndex ν (u i)) x * channel (sites ν (u i)) (signs m m) x)
      atTop (𝓝 (channel K (signs m m) (positions x) -
        FirstZero.Ball.weight Δ x * channel K (signs m m) x)) := by
  have hw : Tendsto (fun i => FirstZero.Ball.weight (axisIndex ν (u i)) x)
      atTop (𝓝 (FirstZero.Ball.weight Δ x)) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    exact tendsto_const_nhds.rpow (ha.1.const_mul 2) (.inl (radius_pos (hz i)).ne')
  exact (ha.charge (signs m m) (injective hi)).sub (hw.mul (ha.charge _ hi))

theorem Bound.limit (h : Bound ν x) (hν : IsFreeBoundaryState betaChi ν)
    (hu : Tendsto u atTop atTop) (ha : Along (sites ν) (axisIndex ν) u K Δ)
    (hi : Function.Injective x) (hz : Away x) :
    channel K (signs m m) (positions x) ≤ FirstZero.Ball.weight Δ x * channel K (signs m m) x := by
  apply sub_nonpos.mp
  by_contra! he
  have ht := channel_limit ha hi hz
  obtain ⟨i, hi', hb⟩ := ((ht.eventually_const_lt (half_lt_self he)).and
    (hu.eventually (h _ (half_pos he)))).exists
  rw [defect_eq hν] at hi'
  exact hi'.not_ge ((div_le_iff₀ (pow_pos (half_pos (axial_pos hν _)) m)).mpr hb)

theorem Bound.equality (h : Bound ν x) (h' : Bound ν (positions x))
    (hν : IsFreeBoundaryState betaChi ν) (hu : Tendsto u atTop atTop)
    (ha : Along (sites ν) (axisIndex ν) u K Δ)
    (hi : Function.Injective x) (hz : Away x) :
    channel K (signs m m) (positions x) = FirstZero.Ball.weight Δ x * channel K (signs m m) x := by
  have hp : 0 ≤ FirstZero.Ball.weight Δ x :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (radius_pos (hz i)).le _
  refine le_antisymm (h.limit hν hu ha hi hz) ?_
  have hl := mul_le_mul_of_nonneg_left (h'.limit hν hu ha (injective hi) (away hz)) hp
  rwa [positions_twice, ← mul_assoc, mul_comm (FirstZero.Ball.weight Δ x) (FirstZero.Ball.weight Δ (positions x)),
    cancel hz, one_mul] at hl

theorem Upper.test (h : Upper ν) (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) : Test ν := by
  apply (test_iff_balanced hν).mpr
  intro m hm
  obtain ⟨x, hx, hz, hs, hw⟩ := h m hm
  have ht := (UniqueCFT.Kelvin.hasFDerivAt_positions hz).continuousAt.tendsto
  rw [hs] at ht
  refine ⟨x, hx, hz, ?_⟩
  filter_upwards [hw, ht.eventually hw, near hz,
    (UniqueCFT.isOpen_distinct_config _).eventually_mem hx] with y hy h' h₁ h₂
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨k, hk, _, _, ha, _⟩ := extracts_axis hg hν hS hp u hu
  have he := hy.equality h' hν (hu.comp hk) ha h₂ h₁
  exact ⟨k, (sub_eq_zero.mpr he) ▸ channel_limit ha h₂ h₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect
end
