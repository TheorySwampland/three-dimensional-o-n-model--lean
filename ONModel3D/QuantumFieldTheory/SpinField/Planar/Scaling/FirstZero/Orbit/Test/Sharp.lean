module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test.Lift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Linear.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Row

/-! The negative block supplies the full remote factor for both
linear readings. Cancelling it after the endpoint averages gives
bounds independent of the remote radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test

open Collision Filter
open Return (Tail)
open Collision.Probe (Control sharp_at Ends extra map_scale link_nonneg_at pairMap_apply tripleMap_apply)
open Cloud (Stage)
open Collision.Evolution (Budget BudgetAt)
open Collision.Projection (Reading base positive)
open Collision.Ring (factor link)
open Replica.Free (Legs)

theorem main_control_at (U : Tail) {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ}
    (hn : (U.val : Filter ℕ) ≤ Γ.net)
    (W : Peak.Windows) (k : ℕ) (hc : Γ.rate W.r ≤ Q.C) (hQ : 1 ≤ Q.T)
    {M : ℝ} (hM : 0 < M) {H : ℝ} (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ L : ℝ, 0 < L ∧
      ∀ {R t : ℝ}, 10 ≤ R → Probe.Ratio Γ k H R → Q.M * |t| ≤ 1/16 →
      ∀ v w : ℝ × ℝ, positive v → positive w → Evolution.size v ≤ M → Evolution.size w ≤ M →
      ∀ᶠ a in (stage U : Filter Stage), Control W a.2 (link ν z a.2)
        (Projection.mainAt ν z Γ (base W |t|) k R v w a) η C L := by
  obtain ⟨C,hC,hb⟩ := sharp_at (Q := Q) W k hc hQ hH
  let D := Projection.coefficient k * (2*M) * (2*M)
  have hcoeff := Projection.coefficient_pos k
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D*C, mul_pos hD hC, fun η hη => ?_⟩
  obtain ⟨L,hL,he⟩ := hb η hη
  refine ⟨D*L, mul_pos hD hL, ?_⟩
  intro R t hr hratio ht v w hv hw hv' hw'
  have hu := Projection.unit_pos_at Γ ((by norm_num : (0 : ℝ) < 10).trans_le hr) k
  have hnet : Tendsto Prod.snd (stage U : Filter Stage) Γ.net :=
    ((tendsto_snd.mono_left curry_le_prod).mono_left (stage_le U)).mono_right hn
  filter_upwards [hnet.eventually (he hr hratio ht),
    lift_field U ν z (base W |t|) k R W W.pos v w hv hw hv' hw'] with a ha hl
  have bound (f : Reading →ₗ[ℝ] ℝ) (A : ℝ) (hA : 0 ≤ A)
      (hf : ∀ P N : Legs, Ends W R W.r a.2 k P N →
        f (extra ν z (base W |t|) a.2 P N) ≤ A * Projection.unitAt Γ R k) :
      f (Projection.mainAt ν z Γ (base W |t|) k R v w a) ≤ D*A := by
    unfold Projection.mainAt Projection.scaleReading
    rw [map_scale]
    refine (mul_le_mul_of_nonneg_left (hl f _ (mul_nonneg hA hu.le) hf)
      (div_pos hcoeff hu).le).trans_eq ?_
    unfold D
    field_simp
  constructor
  · intro i hi j hj
    have hg := link_nonneg_at Q.control.free z a.2 i j
    rw [← pairMap_apply, mul_assoc D C]
    refine bound _ _ (mul_nonneg hC.le (add_nonneg hg zero_le_one)) fun P N hpn => ?_
    exact ((ha hpn).1 i hi j hj).trans_eq (mul_right_comm _ _ _)
  · intro b hb'
    rw [← tripleMap_apply]
    exact bound _ _ hL.le fun P N hpn => (ha hpn).2 b hb'

theorem main_control (U : Tail) {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ}
    (W : Peak.Windows) (k : ℕ) (hc : factor Δ W.r ≤ Q.C) (hQ : 1 ≤ Q.T)
    {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ L : ℝ, 0 < L ∧
      ∀ {R t : ℝ}, 10 ≤ R → Q.M * |t| ≤ 1/16 →
      ∀ v w : ℝ × ℝ, positive v → positive w → Evolution.size v ≤ M → Evolution.size w ≤ M →
      ∀ᶠ a in (stage U : Filter Stage), Control W a.2 (link ν z a.2)
        (Projection.main ν z Δ (base W |t|) k R v w a) η C L := by
  obtain ⟨C,hC,hb⟩ := main_control_at U (Q := Q.general) U.property W k hc hQ hM zero_lt_one
  refine ⟨C,hC,fun η hη => ?_⟩
  obtain ⟨L,hL,he⟩ := hb η hη
  refine ⟨L,hL,?_⟩
  intro R t hr ht
  exact he hr (Probe.ratio_power Δ k R) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test
