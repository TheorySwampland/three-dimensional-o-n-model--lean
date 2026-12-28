module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port.Ordinary

/-! The ordinary entrance estimate in every sufficiently large box.
The same constant works for all source sites and all exterior radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port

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

open NonGaussian.Bridge.Chain.Signed (environment environment_jump)
open NonGaussian.Bridge (response_nonneg)
open Current.Twist.Row.Jump (mean)
open Filter

variable {p : ↥(box N) → ℝ} {x : ↥(box N)}
local notation "D" => environment G p
local notation "S" => Weak.left s N
local notation "P" => place N 0


namespace LocalSource

variable (h : LocalSource s p x)
include h

theorem trial (u : Remote.Uniform betaChi_pos.le K N l t)
    (ht : 4*(l*t) ≤ s) : Weak.Trial D Subtype.val P x S betaChi K s t := by
  intro z hz a ha f hf hu hm
  have hb (y : ↥(box N)) (hy : y ∈ S) : y.val-z ∉ box (l*t) :=
    Remote.zone_small h.positive ht hz (mem_left.mp hy)
  have hg := u.ordinary _ z _ (Remote.ordinary_frame betaChi_pos.le hb)
    p h.nonneg h.upper (h.clear (by omega) hz) x (h.outside (by omega) hz)
  rw [h.row hz,mul_left_comm K] at hg
  have hs (i) (hi : i ∈ S) : p i = 1 :=
    h.near _ (Cut.box_subset (by omega : s ≤ 4*s) (mem_left.mp hi))
  have hw (i : ↥(box N)) (hi : i.val-z ∈ box (3*t)) : p i = 1 :=
    h.near _ (Cut.box_subset (by omega : 3*s ≤ 4*s)
      (by simpa only [add_sub_cancel] using zone_mem hz hi))
  have hx : target (@Subtype.val Site (· ∈ box N)) z t =
      Source.physical (fun y => y.val-z ∈ box t) := by
    funext i
    cases i <;> rfl
  rw [hx]
  exact Depletion.field_env hg h.nonneg (h.live.symm ▸ one_pos) hs hw a ha f hf hu hm

theorem on_peak (ht : ∀ i ≤ s, Peak betaChi i → M < quotient betaChi (2^i) →
      Remote.Uniform betaChi_pos.le K N l (2^i)) (hl : 1 ≤ l) :
    OnPeak D Subtype.val P x S betaChi K M (4*l) s := by
  intro i hi hi' hu
  have hx := (Nat.lt_two_pow_self (n := i)).le.trans
    ((Nat.le_mul_of_pos_left _ (show 0 < 4*l by omega)).trans hi)
  exact h.trial (ht i hx hi' hu) (by rwa [mul_assoc] at hi)

end LocalSource

theorem ordinary (ht : Current.BoundedTwist) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ {p : ↥(box N) → ℝ} {x : ↥(box N)}, LocalSource s p x →
        fixed (environment (freeGraph betaChi_pos.le (box N)) p) x (Weak.left s N) *
          Wire.weight betaChi s ≤ B * ∑ y ∈ box (3*s),
            response (environment (freeGraph betaChi_pos.le (box N)) p) 1 x (place N 0 y) := by
  obtain ⟨H,hH,hc⟩ := cap ht
  obtain ⟨l,hl,K,M,hK,hM,hp⟩ := Remote.peaks ht
  obtain ⟨n,hn⟩ := exists_nat_gt (H^2 * slidingConstant)
  let L := max (4*l) n
  have hL : 4*l ≤ L := le_max_left _ _
  refine ⟨Weak.bound H K M L,Weak.bound_pos H K M L,fun s => ?_⟩
  have hb : betaChi ∈ Set.Icc (betaChi/2) betaChi := ⟨half_le_self betaChi_pos.le,le_rfl⟩
  have he : ∀ᶠ N : ℕ in atTop, ∀ i ≤ s, Peak betaChi i → M < quotient betaChi (2^i) →
      Remote.Uniform betaChi_pos.le K N l (2^i) := by
    refine (eventually_all_finite (Set.finite_Iic s)).mpr fun i _ => ?_
    by_cases hi : Peak betaChi i ∧ M < quotient betaChi (2^i)
    · exact (hp ⟨betaChi,hb⟩ i hi.1 hi.2).mono fun _ h _ _ => h
    exact Eventually.of_forall fun _ h h' => (hi ⟨h,h'⟩).elim
  filter_upwards [he] with N hn'
  intro p x h
  exact h.frame.select (h.arm (hc N)) ((h.on_peak hn' (by omega)).weaken hL)
    ⟨betaChi_pos,le_rfl⟩ (zero_lt_one.trans_le hH) hK.le hM (by omega)
    (hn.le.trans (Nat.cast_le.mpr (le_max_right _ _))) le_rfl
    (fun y _ => by simpa only [sub_zero] using Remote.self_place 0 y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port
