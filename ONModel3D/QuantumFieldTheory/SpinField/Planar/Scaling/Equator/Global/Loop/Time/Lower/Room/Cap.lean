module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Room.Limit
public import UniqueCFT.Entropy.Pulse.ThinRange
public import UniqueCFT.Entropy.Pulse.NotchCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Place a rectangle inside a capped tube and control all shallow tests at one depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Room

open Set Real Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (test)
open Arm.Slot.Step.Jump
open StatisticalMechanics
open NonGaussian (betaChi)
open scoped Pointwise

open MeasureTheory Metric PulseWord.Algebra
open UniqueCFT.Geometry.Pulse (above rectangle open_rectangle bounded_rectangle)
open UniqueCFT.Geometry.Wedge (Net conjugate_commutant)
open UniqueCFT.Entropy.Pulse (planeNet)
open Isolated (ExteriorFinite)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H} {M : Set ℂ → VonNeumannAlgebra H}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {W D w h K : ℝ} {X Y B C : Set ℂ}


open UniqueCFT.Geometry.Pulse (open_above capWindow capWidth open_capWindow)
open UniqueCFT.Entropy.Pulse (ThinRange IsolatedCost shallowWindow open_shallowWindow)
open scoped Topology

variable {S : UniqueCFT.Geometry.Wedge.System H} {L m e R : ℝ}

theorem cap (hΩ : ‖Ω‖ = 1) (hu : S.modular.vacuum = Ω) (hm : 0 < m)
    (he : e ≤ h) (hd : h ≤ 2*R) :
    chargeAt Ω (planeNet S.net (above 0)).commutant
      (planeNet S.net (capWindow (2*R) L)).commutant (planeNet S.net (shallowWindow L m e)) ≤
    chargeAt Ω (planeNet S.net (above 0)).commutant
      (planeNet S.net (rectangle (-(L/2)) (L/2) (2*R))).commutant
      (planeNet S.net (rectangle (-(L/2-m)) (L/2-m) h)) := by
  let x := L/2
  let f : ℂ → ℂ := fun z => z + (x:ℂ)
  have hw : S.weyl.op (-x) 0 Ω = Ω := by rw [← hu,S.vacuum_weyl]
  have ha : (fun z => z + (x:ℂ)) ⁻¹' above 0 = above 0 := by ext z; simp [above]
  have hs : f ⁻¹' shallowWindow L m e ⊆ rectangle (-(L/2-m)) (L/2-m) h := by
    intro z hz
    simp only [f,x,mem_preimage,shallowWindow,mem_ofPred_eq,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,add_zero] at hz
    exact ⟨⟨by linarith only [hz.1],by linarith only [hz.2.1]⟩,hz.2.2.1,hz.2.2.2.trans_le he⟩
  have hc : rectangle (-(L/2)) (L/2) (2*R) ⊆ f ⁻¹' capWindow (2*R) L := by
    intro z hz
    have hw' : 0 ≤ capWidth (2*R) z.im := Real.sqrt_nonneg _
    simp only [f,x,mem_preimage,capWindow,mem_ofPred_eq,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,add_zero]
    exact ⟨hz.2.1,hz.2.2,by linarith only [hz.1.1,hw'],by linarith only [hz.1.2,hw']⟩
  have h₀ : f ⁻¹' shallowWindow L m e ⊆ above 0 := fun _ hz => (hs hz).2.1
  have hi := hs.trans (nested (show L/2-m ≤ L/2 from sub_le_self _ hm.le) hd)
  have hk := Pulse.planeNet_monotone S.net
  rw [← chargeAt_fixed _ hΩ hw,← conjugate_commutant,← conjugate_commutant,
    Pulse.Capped.plane_move _ _ (open_above _),ha,
    Pulse.Capped.plane_move _ _ (open_capWindow _ _),
    Pulse.Capped.plane_move _ _ (open_shallowWindow _ _ _)]
  exact (chargeAt_le_of_interval hΩ le_rfl (anti (hk hc)) (anti (hk h₀)) (anti (hk hi))).trans
    (chargeAt_mono _ _ _ (hk hs))

variable [TopologicalSpace.SeparableSpace H] (hν : IsFreeBoundaryState betaChi ν)
    (hu : S.modular.vacuum = Ω) (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1)
    (hl : PlanarLocal (planeNet S.net)) (hr : PlanarRigid Ω (planeNet S.net))
    (hc : CircleCover (planeNet S.net) 1) (ho : Notch.Outer (planeNet S.net))
    (hp : Pairs Ω (planeNet S.net) t V) (he : Enlargement Ω (planeNet S.net) t V)

include hν hu ht hV hΩ hl hr hc ho hp he

theorem isolated : IsolatedCost Ω (planeNet S.net) := by
  intro L m e r s hm hL he' her hrs _
  obtain ⟨R,hrR,hRs⟩ := exists_between hrs
  have hR : e < 2*R := by linarith only [he',her,hrR]
  refine ⟨R,⟨hrR,hRs⟩,ne_top_of_le_ne_top ?_ (cap hΩ hu hm le_rfl hR.le)⟩
  exact large hν ht hV hΩ hl hr hc ho hp he (by linarith only [hL]) he'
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
  have hC : Tendsto C atTop (𝓝 0) := thin hν ht hV hΩ hl hr hc ho hp he hw hW hd hu₀ hu₁
  have hf (n : ℕ) : C n ≠ ⊤ := large hν ht hV hΩ hl hr hc ho hp he hw (hu₀ n) hW (hu₂ n)
  refine ⟨fun n => (C n).toReal,?_,?_⟩
  · simpa only [Function.comp_def, ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hC
  intro n e _ he₁ he₂
  have hk : e ≤ u n := le_min he₁.le ((lt_div_iff₀' (mul_pos two_pos (hR n))).mpr he₂).le
  rw [ENNReal.ofReal_toReal (hf n)]
  exact cap hΩ hu hm hk (hu₂ n).le

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
