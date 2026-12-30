module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Room.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Room.Common
import Mathlib.Tactic.Linarith

/-! The physical cap, thin range, and common probe estimates need
the same plane bounds, with no change of the temperature sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room

open Set Real Filter MeasureTheory Metric
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep PulseWord.Algebra
open UniqueCFT.Geometry.Pulse (above rectangle open_rectangle bounded_rectangle)
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Entropy.Pulse (planeNet)
open Equator.Arm.Slot.Step.Jump
open Equator.Loop.Time
open Lower.Contact (test)
open scoped ENNReal Pointwise Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H} {M : Set ℂ → VonNeumannAlgebra H}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot]
  {b : ℕ → Length.Band} {W D w h K : ℝ} {X Y B C : Set ℂ}
open UniqueCFT.Entropy.Pulse (ThinRange IsolatedCost)
open UniqueCFT.Modular.Inclusion (Ground)
open Lower.Room (cap)

section

variable {S : UniqueCFT.Geometry.Wedge.System H}

variable [TopologicalSpace.SeparableSpace H] (hprice : Price b t U) (hbound : Bounds b t U)
    (hu : S.modular.vacuum = Ω) (hV : V ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1)
    (hl : PlanarLocal (planeNet S.net)) (hr : PlanarRigid Ω (planeNet S.net))
    (hc : CircleCover (planeNet S.net) 1) (ho : Notch.Outer (planeNet S.net))
    (hp : Pairs b Ω (planeNet S.net) t V) (he : Enlargement b Ω (planeNet S.net) t V)

include hprice hbound hu hV hΩ hl hr hc ho hp he

theorem isolated : IsolatedCost Ω (planeNet S.net) := by
  intro L m e r s hm hL he' her hrs _
  obtain ⟨R,hrR,hRs⟩ := exists_between hrs
  have hR : e < 2*R := by linarith only [he',her,hrR]
  refine ⟨R,⟨hrR,hRs⟩,ne_top_of_le_ne_top ?_ (cap hΩ hu hm le_rfl hR.le)⟩
  exact large hprice hbound hV hΩ hl hr hc ho hp he (by linarith only [hL]) he'
    (sub_lt_self _ hm) hR

theorem range : ThinRange Ω (planeNet S.net) := by
  refine ⟨1,one_pos,?_⟩
  intro L m hm hL
  let R : ℕ → ℝ := fun n => 4^n*1
  let d : ℕ → ℝ := fun n => 2*R n
  let u : ℕ → ℝ := fun n => min (R n) (m^2/d n)
  have hw : 0 < L/2-m := by linarith only [hL]
  have hW := sub_lt_self (L/2) hm
  have hR (n : ℕ) : 0 < R n := by unfold R; positivity
  have hd : Tendsto d atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).atTop_mul_const
      one_pos).const_mul_atTop two_pos
  have hu₀ (n : ℕ) : 0 < u n :=
    lt_min (hR n) (div_pos (sq_pos_of_pos hm) (mul_pos two_pos (hR n)))
  have hu₁ : Tendsto u atTop (𝓝 0) :=
    squeeze_zero (fun n => (hu₀ n).le) (fun _ => min_le_right ..)
      (tendsto_const_nhds.div_atTop hd)
  have hu₂ (n : ℕ) : u n < d n :=
    (min_le_left ..).trans_lt (by change R n < 2*R n; linarith only [hR n])
  let C : ℕ → ℝ≥0∞ := fun n => chargeAt Ω (planeNet S.net (above 0)).commutant
    (planeNet S.net (rectangle (-(L/2)) (L/2) (d n))).commutant
    (planeNet S.net (rectangle (-(L/2-m)) (L/2-m) (u n)))
  have hC : Tendsto C atTop (𝓝 0) := thin hprice hbound hV hΩ hl hr hc ho hp he hw hW hd hu₀ hu₁
  have hf (n : ℕ) : C n ≠ ⊤ := large hprice hbound hV hΩ hl hr hc ho hp he hw (hu₀ n) hW (hu₂ n)
  refine ⟨fun n => (C n).toReal,?_,?_⟩
  · simpa only [Function.comp_def, ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hC
  intro n e _ he₁ he₂
  have hk : e ≤ u n := le_min he₁.le ((lt_div_iff₀' (mul_pos two_pos (hR n))).mpr he₂).le
  rw [ENNReal.ofReal_toReal (hf n)]
  exact cap hΩ hu hm hk (hu₂ n).le

end

theorem probe [TopologicalSpace.SeparableSpace H] {G : Ground H}
    (hprice : Price b t U) (hbound : Bounds b t U) (hV : V ≤ Light.mesh U)
    (hΩ : ‖G.vacuum‖ = 1)
    (hm : PlanarLocal (planeNet G.net)) (hr : PlanarRigid G.vacuum (planeNet G.net))
    (hc : CircleCover (planeNet G.net) 1) (ho : Notch.Outer (planeNet G.net))
    (hp : Pairs b G.vacuum (planeNet G.net) t V) (he : Enlargement b G.vacuum (planeNet G.net) t V) :
    ∃ K : ℝ, 0 ≤ K ∧ Lower.ProbePrice G K := by
  obtain ⟨K,hK,hk⟩ := hbound.large (show (0:ℝ) < 1/16 by norm_num)
    (show (0:ℝ) < 1/256 by norm_num) (show (1:ℝ)/16 < 1/4 by norm_num)
    (show (1:ℝ)/256 < 1/4 by norm_num)
  refine ⟨K,hK,fun w hw => ?_⟩
  have h₀ : 0 < w/4 := by positivity
  have h₁ : w/4 < w/2 := by linarith only [hw]
  apply charge (w := w/16) (h := w/256) hprice hV hΩ hm hr hc ho hp he
    (by linarith only [hw]) (by linarith only [hw]) h₀ h₀ h₁ h₁
  simpa only [div_eq_mul_inv,one_mul] using hk w hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room
end
