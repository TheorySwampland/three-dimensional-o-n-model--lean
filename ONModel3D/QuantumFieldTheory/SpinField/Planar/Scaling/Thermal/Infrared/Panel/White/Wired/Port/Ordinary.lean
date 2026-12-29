module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Input
import Mathlib.Tactic.Linarith

/-! Uniform selection for an ordinary source after removing the outer root.
The source geometry is independent of the graph temperature. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Port

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open Equator.Window.Ramp.Budget.Trial.Wired.Port (LocalSource)
open NonGaussian.Bridge (freeGraph response response_comm)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot fixed)
open Thermal.Length Thermal.Length.Weak
open Thermal.Length.Arrival (place place_eq)
open Critical

variable {s d N r t l : ℕ} {c z : Site} {A : Finset ↥(box N)} {K H M : ℝ}
variable (β : Length.Band)

open NonGaussian.Bridge.Chain.Signed (environment environment_jump)
open NonGaussian.Bridge (response_nonneg)
open Current.Twist.Row.Jump (mean)
open Filter

variable {p : ↥(box N) → ℝ} {x : ↥(box N)}
local notation "S" => Weak.left s N
local notation "P" => place N 0


variable (h : LocalSource s p x)
include h

private theorem source_frame : Local (environment (freeGraph (in_band β.property).1.le (box N)) p) Subtype.val x S s := by
  refine ⟨fun _ hi => mem_left.mp hi,?_,fun i j hij _ => Linear.step_norm (hb := (in_band β.property).1.le) ?_⟩
  · exact fun hi => h.away (Cut.box_subset (by omega : 3*s ≤ 4*s) hi)
  intro hz
  exact hij (by rw [environment_jump,hz,mul_zero])

private theorem source_arm (hc : ∀ r : ℕ, 1 ≤ r → ∀ x : ↥(box N), ∀ B : Finset ↥(box N),
    (∀ i ∈ B, (r:ℝ) ≤ 4*‖i.val-x.val‖) →
      fixed (freeGraph (in_band β.property).1.le (box N)) x B ≤ H * Thermal.Length.Weak.level β r) : Arm (environment (freeGraph (in_band β.property).1.le (box N)) p) Subtype.val S β H s := by
  intro y hy _
  refine le_trans ?_ (hc s h.positive y S ?_)
  · refine fixed_embedding (environment (freeGraph (in_band β.property).1.le (box N)) p) (freeGraph (in_band β.property).1.le (box N)) (Function.Embedding.refl _) (Function.Embedding.refl _)
      (fun _ => rfl) (fun _ => rfl) ?_ (fun _ hi => hi) y
    intro e
    exact (((freeGraph (in_band β.property).1.le (box N))).weaken_mono h.upper e).trans_eq (congrFun ((freeGraph (in_band β.property).1.le (box N))).weaken_one e)
  intro i hi
  have hm := norm_le_norm_sub_add y.val i.val
  rw [norm_sub_rev] at hm
  linarith only [hy,hm,mem_box_norm.mp (mem_left.mp hi)]

private theorem local_row (hz : z ∈ zone s t) :
    mean (freeGraph (in_band β.property).1.le (box N)) p (id ∘ place N z) (box (3*t)) x =
      Real.sqrt (p x) * (Weak.row (environment (freeGraph (in_band β.property).1.le (box N)) p) P x z (3*t) / (box (3*t)).card) := by
  rw [mean,Weak.row,← mul_div_assoc,mul_sum]
  refine congrArg (· / ((box (3*t)).card:ℝ)) (sum_congr rfl fun y hy => ?_)
  have he : (place N z y).val = z+y :=
    place_eq (fun _ hu => Cut.box_subset (by have := h.room; omega : 3*s ≤ N)
      (zone_mem hz hu)) _ hy
  have hh : (place N z y).val ∈ box (3*s) := by rw [he]; exact zone_mem hz hy
  have hp : place N z y = P (z+y) := by simp only [place,zero_add]
  have hx : p (place N z y) = 1 := h.near _ (Cut.box_subset (by omega : 3*s ≤ 4*s) hh)
  rw [Function.comp_apply,id_eq,Equator.Window.Ramp.Budget.Trial.Wired.Depletion.response_scale,hx,Real.sqrt_one,mul_one,hp]

private theorem source_trial (u : Remote.Uniform (in_band β.property).1.le K N l t)
    (ht : 4*(l*t) ≤ s) : Weak.Trial (environment (freeGraph (in_band β.property).1.le (box N)) p) Subtype.val P x S β K s t := by
  intro z hz a ha f hf hu hm
  have hb (y : ↥(box N)) (hy : y ∈ S) : y.val-z ∉ box (l*t) :=
    Remote.zone_small h.positive ht hz (mem_left.mp hy)
  have hg := u.ordinary _ z _ (Remote.ordinary_frame (in_band β.property).1.le hb)
    p h.nonneg h.upper (h.clear (by omega) hz) x (h.outside (by omega) hz)
  rw [local_row β h hz,mul_left_comm K] at hg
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
  exact Equator.Window.Ramp.Budget.Trial.Wired.Depletion.field_env hg h.nonneg (h.live.symm ▸ one_pos) hs hw a ha f hf hu hm

private theorem on_peak (ht : ∀ i ≤ s, Peak β i → M < quotient β (2^i) →
      Remote.Uniform (in_band β.property).1.le K N l (2^i)) (hl : 1 ≤ l) :
    OnPeak (environment (freeGraph (in_band β.property).1.le (box N)) p) Subtype.val P x S β K M (4*l) s := by
  intro i hi hi' hu
  have hx := (Nat.lt_two_pow_self (n := i)).le.trans
    ((Nat.le_mul_of_pos_left _ (show 0 < 4*l by omega)).trans hi)
  exact source_trial β h (ht i hx hi' hu) (by rwa [mul_assoc] at hi)

omit h

theorem ordinary (ht : Current.BoundedTwist) :
    ∃ B : ℝ, 0 < B ∧ ∀ (β : Length.Band) (s : ℕ), ∀ᶠ N : ℕ in atTop,
      ∀ {p : ↥(box N) → ℝ} {x : ↥(box N)}, LocalSource s p x →
        fixed (environment (freeGraph (in_band β.property).1.le (box N)) p) x (Weak.left s N) *
          Wire.weight β s ≤ B * ∑ y ∈ box (3*s),
            response (environment (freeGraph (in_band β.property).1.le (box N)) p) 1 x (place N 0 y) := by
  obtain ⟨H,hH,hc⟩ := remote_of_boundedTwist ht
  obtain ⟨l,hl,K,M,hK,hM,hp⟩ := Remote.peaks ht
  obtain ⟨n,hn⟩ := exists_nat_gt (H^2 * slidingConstant)
  let L := max (4*l) n
  have hL : 4*l ≤ L := le_max_left _ _
  refine ⟨Weak.bound H K M L,Weak.bound_pos H K M L,fun β s => ?_⟩
  have hb := in_band β.property
  have he : ∀ᶠ N : ℕ in atTop, ∀ i ≤ s, Peak β i → M < quotient β (2^i) →
      Remote.Uniform (in_band β.property).1.le K N l (2^i) := by
    refine (eventually_all_finite (Set.finite_Iic s)).mpr fun i _ => ?_
    by_cases hi : Peak β i ∧ M < quotient β (2^i)
    · exact (hp β i hi.1 hi.2).mono fun _ h _ _ => h
    exact Eventually.of_forall fun _ h h' => (hi ⟨h,h'⟩).elim
  filter_upwards [he] with N hn'
  intro p x h
  exact (source_frame β h).select (source_arm β h (hc β hb · · N)) ((on_peak β h hn' (by omega)).weaken hL)
    hb (zero_lt_one.trans_le hH) hK.le hM (by omega)
    (hn.le.trans (Nat.cast_le.mpr (le_max_right _ _))) le_rfl
    (fun y _ => by simpa only [sub_zero] using Remote.self_place 0 y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Port
