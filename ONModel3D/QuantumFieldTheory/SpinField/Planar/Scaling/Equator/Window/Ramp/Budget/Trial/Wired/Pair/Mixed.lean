module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Leg
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # A criterion for the mixed three-point response

The cutoff and the amplification of the ordinary two-point sum may
depend on the distant spin. The coefficient of the second harmonic
on the enlarged box is fixed before choosing that spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair

open MeasureTheory Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram Filter
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos axial axial_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Bridge (freeGraph response)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot root fixed)
open Thermal.Length.Weak (left mem_left sample)
open Thermal.Length.Arrival (four)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Plan.Scale

open Thermal.Length.Weak.Exterior (hard)

def Mixed (ν : State) (a : ℕ) (D : ℝ) : Prop :=
  ∀ᶠ L : ℕ in atTop, ∃ K : ℝ, 0 < K ∧
    ∀ s d : ℕ, 1 ≤ s → 4096 * (L*s) ≤ d → ∀ᶠ N : ℕ in atTop,
      ∀ x : ↥(box N), ‖x.val‖ = ↑(L*s:ℕ) →
      hard (graph d N) (inner s N) none (some x) ≤
        K / ((s:ℝ)^3 * leg ν s) * panel s d x +
        D * mass (a*s) d N * fixed (graph d N) (some x) (inner (a*s) N)

private theorem combine {b c p t r K D Z s f B δ m : ℝ}
    (hs : 0 < s) (hf : 0 < f) (hK : 0 < K) (hD : 0 < D) (hZ : 0 < Z)
    (hn : 0 ≤ b) (hp : p ≤ B * s^3 * f^2 * r) (hc : c ≤ δ * f)
    (ht : t ≤ K / (s^3 * f) * p + D * b * c) (hm : m * f ≤ Z * t) :
    m ≤ Z * K * B * r + (Z * D * δ) * b := by
  apply le_of_mul_le_mul_right _ hf
  have he := ht.trans (add_le_add (mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ K / (s^3 * f)))
    (mul_le_mul_of_nonneg_left hc (mul_nonneg hD.le hn)))
  refine (hm.trans (mul_le_mul_of_nonneg_left he hZ.le)).trans_eq ?_
  field_simp

variable {ν : State} {α A C D : ℝ} {a : ℕ}

theorem step_of_mixed (h : Growth ν α C) (ht : Current.BoundedTwist)
    (hA : 0 < A) (hp : TwoPoint ν A) (hD : 0 < D) (hm : Mixed ν a D)
    {ε : ℝ} (he : 0 < ε) : ∃ L : ℕ, a ≤ L ∧ ∃ K : ℝ, Step ν a L K ε := by
  obtain ⟨H,hH,hr⟩ := roof h ht
  let Z := 128 * C * H
  have hZ : 0 < Z := mul_pos (mul_pos (by norm_num) h.constant_pos) hH
  let δ := ε / (Z*D)
  have hh := distant h ht (show 0 < δ from div_pos he (mul_pos hZ hD)) a
  obtain ⟨L,⟨K,hK,hm'⟩,hL,hl,hr'⟩ :=
    (hm.and ((eventually_ge_atTop a).and ((eventually_ge_atTop 3).and hh))).exists
  refine ⟨4096*L,by omega,Z*K*(343*A*C*(L:ℝ)^2),?_⟩
  intro s d hs hd
  rw [Nat.mul_assoc] at hd
  have hd' : s ≤ d := by have := Nat.mul_le_mul_right s hl; omega
  filter_upwards [eventually_ge_atTop (d+1),hm' s d hs hd.le,
    panel_le h hA hp hs hl (show 100 * (L*s) ≤ d by omega)] with N hN hm'' hp'
  obtain ⟨x,hx⟩ := auxiliary (show L*s ≤ N by omega)
  have hu := price h hs hd' hN (hr s d N hs hd') x
    (Critical.mem_box_norm.mpr (hx.trans_le (Nat.cast_le.mpr (by omega))))
  have heq : Z * D * δ = ε := mul_div_cancel₀ _ (mul_pos hZ hD).ne'
  have hw := combine (Nat.cast_pos.mpr hs) (leg_pos h.free s) hK hD hZ
    (nonneg (a*s) d N) (hp' x hx) (hr' s d N hs (by omega) x hx) (hm'' x hx) hu
  rwa [heq] at hw

theorem of_mixed (h : Growth ν α C) (ht : Current.BoundedTwist)
    (hp : ∃ A : ℝ, 0 < A ∧ TwoPoint ν A)
    (hm : ∃ a : ℕ, 2 ≤ a ∧ ∃ D : ℝ, 0 < D ∧ Mixed ν a D) :
    ∃ H : ℝ, 0 < H ∧ ∀ (o : Site) (s d : ℕ), 1 ≤ s → s ≤ d → Relay.SecondRate ν o s d H := by
  obtain ⟨A,hA,hp⟩ := hp
  obtain ⟨a,ha,D,hD,hm⟩ := hm
  have h₀ : 0 < C * (a:ℝ)^2 := mul_pos h.constant_pos (pow_pos (Nat.cast_pos.mpr
    (by omega : 0 < a)) _)
  have he := div_pos (by norm_num : (0:ℝ) < 1/2) h₀
  obtain ⟨L,hL,K,hk⟩ := step_of_mixed h ht hA hp hD hm he
  exact of_step h ha hL he.le (div_mul_cancel₀ _ h₀.ne').le hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair
end
