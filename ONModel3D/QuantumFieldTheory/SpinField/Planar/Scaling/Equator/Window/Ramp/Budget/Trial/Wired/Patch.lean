module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first Fourier mode between a near box and a single
remote patch. The row conversion is used only at dyadic peaks,
so one large containing free volume suffices for every patch. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response response_comm)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot fixed)
open Thermal.Length Thermal.Length.Weak
open Thermal.Length.Arrival (place place_eq)
open Critical

variable {s d N r t l : ℕ} {c z : Site} {A : Finset ↥(box N)} {K H M : ℝ}
local notation "G" => freeGraph betaChi_pos.le (box N)
local notation "G₁" => identify G (oneRoot A)
local notation "S" => Finset.image some (Weak.left s N)

open Filter
open Thermal.Ring.Patch (τ tau_eq_fixed)

theorem Far.bound (h : Far s d A c) (hc : Cap H N)
    (hH : 0 < H) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hl : 16 ≤ l) (hw : H^2 * slidingConstant ≤ l)
    (hp : OnPeak G₁ (position c) (sample N) none S betaChi K M l s) :
    τ G A (Weak.left s N) * level betaChi s ≤
      343 * Weak.bound H K M l * H * level betaChi d := by
  have hb : betaChi ∈ Set.Ioc 0 betaChi := ⟨betaChi_pos,le_rfl⟩
  have hs := h.positive
  have hd : 1 ≤ d := by have := h.large; omega
  have h₀ := level_pos hb hd
  have h₁ := Weak.bound_pos H K M l
  have h₂ : (box (3*s)).card ≤ (7*s)^3 := by
    rw [Pressure.box_card]
    exact Nat.pow_le_pow_left (by omega) _
  have hh := sum_le_sum (s := box (3*s)) (h.term hc)
  rw [sum_const,nsmul_eq_mul] at hh
  have he := h.reach.select (h.arm hc) hp hb hH hK hM hl hw
    (le_refl (3*s)) h.recover
  rw [weight_eq hb hs] at he
  rw [tau_eq_fixed]
  apply le_of_mul_le_mul_right _ (show 0 < (s:ℝ)^3 by positivity)
  have hx : ((box (3*s)).card:ℝ) ≤ (7*(s:ℝ))^3 := by exact_mod_cast h₂
  rw [mul_assoc,mul_comm (level betaChi s) _]
  refine he.trans ((mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_right hx (by positivity))) h₁.le).trans_eq ?_)
  ring

theorem uniform (ht : Current.BoundedTwist) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ {d : ℕ} {A : Finset ↥(box N)} {c : Site}, Far s d A c →
      τ (freeGraph betaChi_pos.le (box N)) A (Weak.left s N) * level betaChi s ≤
        B * level betaChi d := by
  obtain ⟨H,hH,hc⟩ := cap ht
  obtain ⟨l,hl,K,M,hK,hM,hp⟩ := Remote.peaks ht
  obtain ⟨n,hn⟩ := exists_nat_gt (H^2 * slidingConstant)
  let L := max (4*l) n
  have hL : 4*l ≤ L := le_max_left _ _
  have hx := zero_lt_one.trans_le hH
  have h₀ := Weak.bound_pos H K M L
  refine ⟨343*Weak.bound H K M L*H,by positivity,fun s => ?_⟩
  have hb : betaChi ∈ Set.Icc (betaChi/2) betaChi := ⟨half_le_self betaChi_pos.le,le_rfl⟩
  have he : ∀ᶠ N : ℕ in atTop, ∀ i ≤ s, Peak betaChi i → M < quotient betaChi (2^i) →
      Remote.Uniform betaChi_pos.le K N l (2^i) := by
    refine (eventually_all_finite (Set.finite_Iic s)).mpr fun i _ => ?_
    by_cases hi : Peak betaChi i ∧ M < quotient betaChi (2^i)
    · exact (hp ⟨betaChi,hb⟩ i hi.1 hi.2).mono fun _ h _ _ => h
    exact Eventually.of_forall fun _ h h' => (hi ⟨h,h'⟩).elim
  filter_upwards [he] with N hn'
  intro d A c h
  exact h.bound (hc N) hx hK.le hM (by omega) (hn.le.trans
    (Nat.cast_le.mpr (le_max_right _ _))) ((h.peak hn' (by omega)).weaken hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired
