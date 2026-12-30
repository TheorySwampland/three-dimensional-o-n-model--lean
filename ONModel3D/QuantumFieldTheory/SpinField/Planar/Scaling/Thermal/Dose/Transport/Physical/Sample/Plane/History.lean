module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Plane.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Widen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At height ten the forecasts at all smaller geometric heights agree.
Their uniquely determined preimages form a backward radial trajectory. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample

open Filter MeasureTheory StatisticalMechanics
open Thermal.Exclusion
open Exclusion.Wall (vacuum)
open Exclusion.Detection
open Stress.Fixed (Observable IsBoundedObservable prediction)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

open Wall.Separation.Patch.Density (part part_nonneg part_cost)
open Selection.Threshold (Fiber)
open Mixing (borel borel_pow transition transition_bound)
open Positive.Cross (Frame Space wave)
open Thermal.Exclusion.Delete.Exterior (Motion System radius_limit time_order plate_limit)
open Stress.Fixed.Construction.Displacement (coord_le)

open Mixing (factor factor_pos distance)
open Mirror (Packet)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Fiber} [CompleteSpace P.E]
    {u : Ultrafilter ℕ} {C : Frame P (u : Filter ℕ)} {G : Motion P}
    {n r : ℕ → ℕ} {X : ℕ → Observable} {J : ℕ} {B d e : ℝ}

open Real (exp)
open Selection.Threshold (band)
open Mixing (RegularHeat Advances)

variable (D : P.E →L[ℝ] P.E) (hD : Function.Injective D)
    (ha : ∀ (j : ℕ) (k : ℕ → ℕ), Tendsto (fun i => (k i : ℝ)/n i) u (𝓝 (10-exp (-(j:ℝ)))) →
      ∀ x, Advances C C k (G.terminal (exp (-(j:ℝ))) x) (D ((P.heat ^ j) x)))
    (hu : (u : Filter ℕ) ≤ atTop) (ht : Current.BoundedTwist)
    (hB : System C G n J B) (hh : RegularHeat P)

omit [CompleteSpace P.E] in
private theorem injective_step (hh : RegularHeat P) : Function.Injective P.heat := by
  intro x y he
  by_contra hn
  have hp := hh.positive _ (sub_ne_zero.mpr hn)
  rw [map_sub,he,sub_self,inner_zero_right] at hp
  exact lt_irrefl _ hp

omit [CompleteSpace P.E] in
private theorem power_injective (hh : RegularHeat P) (j : ℕ) : Function.Injective (P.heat ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact fun _ _ h => h
  | succ j ih =>
    rw [pow_succ]
    exact ih.comp (injective_step hh)

include hD ha hu ht hB hh

theorem trajectory (h : Packet ν d n r X) :
    ∃ x ∈ band P.heat d, Strong C (fun i => borel (10*n i) (exchange (X i))) (D x) := by
  obtain ⟨A,hA,hg⟩ := h.growth
  let b := (factor J)⁻¹
  have hb : b ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨inv_pos.mpr (factor_pos J),inv_le_one_of_one_le₀ (by linarith only [hB.separated])⟩
  have hn := h.strict.tendsto_atTop.mono_left hu
  have hlast : Tendsto (fun i => (↑(10*n i : ℕ) : ℝ)/n i) u (𝓝 10) := by
    refine tendsto_const_nhds.congr fun i => ?_
    have hpos := h.positive i
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ (by positivity)]
  have hsel (j : ℕ) : ∃ x : P.E, ‖x‖ ≤ B * (A * b^(-d)) * (exp d)^j ∧
      Strong C (fun i => borel (10*n i) (exchange (X i))) (D ((P.heat ^ j) x)) := by
    have hj := Mirror.radius_mem hb j
    have he : factor J * Mirror.radius b j = exp (-(j:ℝ)) := by
      unfold Mirror.radius b
      exact mul_inv_cancel_left₀ (factor_pos J).ne' _
    have hu' := hg _ hj.1 hj.2
    obtain ⟨x,q,hx,hq,hs,hf⟩ := terminal hB ht hu h hj.1
      (mul_pos hA (Real.rpow_pos_of_pos hj.1 (-d))) hu'
    rw [he] at hq hf
    have hj' : exp (-(j:ℝ)) < 10 := (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (Nat.cast_nonneg j))).trans_lt (by norm_num)
    obtain ⟨hw,hk⟩ := time_order hn hq hlast hj'
    refine ⟨x,?_,hf.advance hs (hw.mono fun _ h => h.le) (ha j _ hk x)⟩
    rw [Mirror.radius_power hb.1] at hx
    simpa only [mul_assoc] using hx
  choose x hx hc using hsel
  have hv : Mirror.History P d x := by
    refine ⟨fun j => ?_,_,mul_pos hB.price (mul_pos hA (Real.rpow_pos_of_pos hb.1 _)),hx⟩
    have he := hD ((hc (j+1)).unique (hc j))
    rw [pow_succ,mul_apply_eq_comp] at he
    exact power_injective hh j he
  refine ⟨x 0,hv.low hh.compact ?_,?_⟩
  · intro y
    by_cases hy : y = 0
    · rw [hy,inner_zero_left]
    exact (hh.positive _ hy).le
  · have h₀ := hc 0
    rw [pow_zero] at h₀
    exact h₀

theorem capture (h : ∀ α > (0:ℝ), Packet ν (e+α) n r X) :
    ∃ x ∈ band P.heat e, Strong C (fun i => borel (10*n i) (exchange (X i))) (D x) := by
  obtain ⟨b,hb,he⟩ := Mirror.band_right P e
  have hx := h (b-e) (sub_pos.mpr hb)
  rw [add_sub_cancel] at hx
  rw [← he]
  exact trajectory D hD ha hu ht hB hh hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample
