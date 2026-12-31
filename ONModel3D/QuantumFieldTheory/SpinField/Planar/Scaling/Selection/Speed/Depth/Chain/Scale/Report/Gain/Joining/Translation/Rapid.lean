module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Law
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A dyadic deletion box small enough for the coefficient rate and large enough for displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open StatisticalMechanics (eventually_subset_box)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {A : Type} [Fintype A]

def radius (n : ℕ) : ℕ := 2^n

def window (n : ℕ) : Finset Site := box (radius n)

def tolerance (k n : ℕ) : ℝ := ((radius n:ℝ)^(4*k+1))⁻¹

def Fast (X : ℕ → Removal A) (W : Series A) : Prop :=
  ∀ p k : ℕ, ∀ a : Site, ∃ L : ℕ, 16 ≤ L ∧ ∀ᶠ n : ℕ in atTop,
    Near (X (L*n)) W a (window n) p k (radius n) (tolerance k n)

/-- Different observables and degrees can require different orders of
displacement. The same removal is used at every translated position. -/
def Smooth (X : ℕ → Removal A) : Prop :=
  ∀ {U : Finset Site} {f : Test A}, Reads U f → ∀ k : ℕ, ∀ a : Site, ∀ L : ℕ, 16 ≤ L →
    ∃ p : ℕ, ∀ z : Site,
      Tendsto (fun n => ((fwdDiff a)^[p] (removed (X (L*n)) a (window n) k f)) z)
        atTop (𝓝 0)

theorem radius_one (n : ℕ) : (1:ℝ) ≤ radius n := by
  unfold radius
  push_cast
  exact one_le_pow₀ (by norm_num)

theorem radius_limit : Tendsto radius atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)

theorem window_contains (S : Finset Site) : ∀ᶠ n : ℕ in atTop, S ⊆ window n :=
  radius_limit.eventually (eventually_subset_box S)

private theorem gain_le (A : Type) [Fintype A] (k n : ℕ) :
    gain (window n) k A (radius n) ≤ (1+54*(k:ℝ)*Fintype.card A)*(radius n:ℝ)^4 := by
  have hn := radius_one n
  have hc : ((window n).card:ℝ) ≤ (3*(radius n:ℝ))^3 := by
    rw [window,box_card]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  unfold gain
  calc
    _ ≤ (radius n:ℝ)^4 + (3*(radius n:ℝ))^3 * k * Fintype.card A * (2*radius n) :=
      add_le_add (one_le_pow₀ hn) (by gcongr)
    _ = _ := by ring

theorem error_limit (A : Type) [Fintype A] (k : ℕ) :
    Tendsto (fun n => 2*tolerance k n * (gain (window n) k A (radius n))^k) atTop (𝓝 0) := by
  let C := 1+54*(k:ℝ)*Fintype.card A
  have ht : Tendsto (fun n => 2*C^k*(radius n:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,Pi.inv_apply,Function.comp_apply] using
      (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp radius_limit).inv_tendsto_atTop.const_mul (2*C^k)
  refine squeeze_zero (fun n => ?_) (fun n => ?_) ht
  · have hg := zero_le_one.trans (gain_one (A := A) (window n) k (radius_one n))
    unfold tolerance
    positivity
  · have hg := zero_le_one.trans (gain_one (A := A) (window n) k (radius_one n))
    have hr := zero_lt_one.trans_le (radius_one n)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg (gain_le A k n) k)
      (by unfold tolerance; positivity : 0 ≤ 2*tolerance k n)).trans_eq ?_
    change 2*tolerance k n * (C*(radius n:ℝ)^4)^k = _
    rw [tolerance,mul_pow,← pow_mul,pow_succ]
    field_simp

variable {W : Series A} {X : ℕ → Removal A}

theorem Fast.invariant (h : Fast X W) (hs : Smooth X) (hb : Bounded W) (k : ℕ) :
    Invariant W k := by
  refine Translation.invariant W hb ?_ k
  intro r hr V f hf a
  obtain ⟨L,hL,he⟩ := h (V.card+r) r a
  obtain ⟨p,hp⟩ := hs hf r a L hL
  refine ⟨fun n => removed (X (L*n)) a (window n) r f,p,fun z => ?_,hp⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (error_limit A r)
  filter_upwards [he,window_contains (StatisticalMechanics.move z V)] with n hn hz
  rw [Real.norm_eq_abs]
  exact hn.compare hr hf le_rfl hz

theorem homogeneous [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {t : ℝ} {μ : Letters A} (h : Fast X W) (hs : Smooth X) (hb : Bounded W)
    (he : Represents W μ t) : Homogeneous μ :=
  he.homogeneous (h.invariant hs hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
