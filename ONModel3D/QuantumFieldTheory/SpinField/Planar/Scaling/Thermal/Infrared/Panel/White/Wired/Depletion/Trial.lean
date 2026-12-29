module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the intact collar test with all initial radii left in place.
The field-to-row conversion transports to the depleted graph with
the same constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Depletion

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion (Ready away clear field_env fixed_zero response_scale)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired (Far position)
open Filter Thermal.Length.Weak
open NonGaussian.Bridge (response_nonneg)
open NonGaussian.Bridge (freeGraph response response_comm)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot fixed)
open Thermal.Length Thermal.Length.Weak
open Thermal.Length.Arrival (place place_eq)
open Critical

abbrev ambient (β : Length.Band) (N : ℕ) := freeGraph (in_band β.property).1.le (box N)

variable {β : Length.Band} {s d N r t l : ℕ} {c z : Site} {A : Finset ↥(box N)} {K H M : ℝ}
local notation "G" => ambient β N
local notation "G₁" => identify G (oneRoot A)
local notation "S" => Finset.image some (Weak.left s N)

open NonGaussian.Bridge.Chain.Signed (environment environment_jump)
variable {q : Option ↥(box N) → ℝ}
local notation "D₁" => environment G₁ q

open Current.Twist.Row.Jump (mean)

def Cap (β : Length.Band) (H : ℝ) (N : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ x : ↥(box N), ∀ B : Finset ↥(box N),
    (∀ i ∈ B, (r:ℝ) ≤ 4*‖i.val-x.val‖) →
      fixed (freeGraph (in_band β.property).1.le (box N)) x B ≤ H * Weak.level β r

variable (h : Far s d A c) (r₀ : Ready s q)
include h in
include h in
theorem frame : Remote.Frame G₁ (oneRoot A) ∅ (position c) 0 (3*s) := by
  have hz : (0 : Site) ∈ box (3*s) := mem_box_norm.mpr (by simp)
  have hv : c ∉ box (3*s) := by simpa only [sub_zero] using h.avoids hz le_rfl
  rw [show position (N := N) c = Remote.optionPos c 0 (N := N) by
    funext i; cases i <;> simp [position,Remote.optionPos]]
  exact Remote.identified_in_box (in_band β.property).1.le hv (by simp) ⟨c,h.located 0 hz _ le_rfl⟩

include h in
theorem reach : Local G₁ (position c) none S s := by
  refine ⟨?_,?_,fun i j hij hj => (frame (β := β) h).jump i j hij
    (Cut.box_subset (by omega : 2*s ≤ 3*s) hj)⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_left.mp hx
  intro hx
  have hi : ‖c‖ ≤ ((3*s:ℕ):ℝ) := mem_box_norm.mp hx
  push_cast at hi
  linarith only [h.separated,hi,Nat.cast_nonneg (α := ℝ) s]

include h in
theorem arm (hc : Cap β H N) : Arm G₁ (position c) S β H s := by
  intro y hy hy'
  cases y with
  | none =>
    change ‖c‖ ≤ 3*s at hy'
    linarith only [h.separated,hy',Nat.cast_nonneg (α := ℝ) s]
  | some x =>
    change 5*(s:ℝ) ≤ 4*‖x.val‖ at hy
    change ‖x.val‖ ≤ 3*s at hy'
    have hx : x.val ∈ box (3*s) := by rw [mem_box_norm]; push_cast; exact hy'
    have hh := fixed_merged G A (Weak.left s N) x
    rw [h.plain hx] at hh
    refine hh.trans (hc s h.positive x _ ?_)
    intro i hi
    rcases mem_union.mp hi with hu|hu
    · have hm := norm_le_norm_sub_add x.val i.val
      rw [norm_sub_rev] at hm
      linarith only [hy,hm,mem_box_norm.mp (mem_left.mp hu)]
    exact (Nat.cast_le.mpr (show s ≤ d by have := h.large; omega)).trans (h.distant x hx i hu)

include h in
theorem local_step : Local D₁ (position c) none S s := by
  refine ⟨(reach (β := β) h).inner,(reach (β := β) h).outer,fun i j hij hj => (reach (β := β) h).step i j ?_ hj⟩
  intro hz
  exact hij (by rw [environment_jump,hz,mul_zero])

include h r₀ in
theorem local_arm (hc : Cap β H N) : Arm D₁ (position c) S β H s := by
  intro y hy hy'
  refine le_trans ?_ (arm h hc y hy hy')
  refine fixed_embedding D₁ G₁ (Function.Embedding.refl _) (Function.Embedding.refl _)
    (fun _ => rfl) (fun _ => rfl) ?_ (fun _ h => h) y
  intro e
  exact ((G₁).weaken_mono r₀.upper e).trans_eq (congrFun (G₁).weaken_one e)

include h r₀

theorem row_scale (hz : z ∈ zone s t) :
    mean G₁ q (oneRoot A ∘ place N z) (box (3*t)) none =
      Real.sqrt (q none) *
        (Weak.row D₁ (Weak.sample N) none z (3*t) / (box (3*t)).card) := by
  rw [mean,Weak.row,← mul_div_assoc,mul_sum]
  refine congrArg (· / ((box (3*t)).card:ℝ)) (sum_congr rfl fun y hy => ?_)
  have he : (place N z y).val = z+y :=
    place_eq (fun _ hu => Cut.box_subset (by have := h.room; omega : 3*s ≤ N)
      (zone_mem hz hu)) _ hy
  have hh : (place N z y).val ∈ box (3*s) := by rw [he]; exact zone_mem hz hy
  have hp : oneRoot A (place N z y) = Weak.sample N (z+y) := by
    rw [h.plain hh]
    simp only [Weak.sample,Function.comp_apply,place,zero_add]
  have hx : q (oneRoot A (place N z y)) = 1 := by
    rw [h.plain hh]
    exact r₀.near _ (Cut.box_subset (by omega : 3*s ≤ 4*s) hh)
  rw [Function.comp_apply,response_scale,hx,Real.sqrt_one,mul_one,hp]

theorem reduced_trial (hp : 0 < q none) (u : Remote.Uniform (in_band β.property).1.le K N l t)
    (ht : 4*(l*t) ≤ s) : Weak.Trial D₁ (position c) (Weak.sample N) none S β K s t := by
  intro z hz a ha f hf hu hm
  have hz' := (mem_filter.mp hz).1
  let v := c-z
  have hv : v ∉ box (l*t) := h.avoids hz' (by omega)
  have hb (x : Option ↥(box N)) (hx : x ∈ S) : Remote.optionPos v z x ∉ box (l*t) := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact Remote.zone_small h.positive ht hz (mem_left.mp hy)
  have hg := u.identified A h.many _ _ _
    (Remote.identified_in_box (in_band β.property).1.le hv hb ⟨c,h.located z hz' (l*t) (by omega)⟩)
    q r₀.nonneg r₀.upper (clear h r₀ (by omega) hz) none hv
  have he (x : Option ↥(box N)) : Remote.optionPos v z x = position c x-z := by
    cases x <;> rfl
  simp only [he] at hg
  rw [row_scale (β := β) h r₀ hz,mul_left_comm K] at hg
  have hs (x) (hx : x ∈ S) : q x = 1 :=
    QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.full h r₀ (Cut.box_subset (by omega : s ≤ 3*s) ((reach (β := β) h).inner _ hx))
  have hw (x : Option ↥(box N)) (hx : position c x-z ∈ box (3*t)) : q x = 1 :=
    QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.full h r₀ (by simpa only [add_sub_cancel] using zone_mem hz hx)
  have hx : target (position (N := N) c) z t =
      Source.physical (fun y => position c y-z ∈ box t) := by
    funext i
    cases i <;> rfl
  rw [hx]
  exact field_env hg r₀.nonneg hp hs hw a ha f hf hu hm

theorem on_peak (hp : 0 < q none)
    (ht : ∀ i ≤ s, Peak β i → M < quotient β (2^i) →
      Remote.Uniform (in_band β.property).1.le K N l (2^i)) (hl : 1 ≤ l) :
    OnPeak D₁ (position c) (Weak.sample N) none S β K M (4*l) s := by
  intro i hi hi' hu
  have hx := (Nat.lt_two_pow_self (n := i)).le.trans
    ((Nat.le_mul_of_pos_left _ (show 0 < 4*l by omega)).trans hi)
  exact reduced_trial (β := β) h r₀ hp (ht i hx hi' hu) (by rwa [mul_assoc] at hi)


omit h r₀
def Rows (β : Length.Band) (K : ℝ) (s N : ℕ) : Prop :=
  ∀ {d : ℕ} {A : Finset ↥(box N)} {c : Site} {q : Option ↥(box N) → ℝ},
    Far s d A c → Ready s q →
    let g := environment (identify (freeGraph (in_band β.property).1.le (box N)) (oneRoot A)) q
    fixed g none (Finset.image some (Weak.left s N)) * Wire.weight β s ≤
      K * ∑ y ∈ box (3*s), response g 1 none (Weak.sample N y)

theorem row_estimate (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β : Length.Band) (s : ℕ), ∀ᶠ N : ℕ in atTop, Rows β K s N := by
  obtain ⟨H,hH,hc⟩ := remote_of_boundedTwist ht
  obtain ⟨l,hl,K,M,hK,hM,hp⟩ := Remote.peaks ht
  obtain ⟨n,hn⟩ := exists_nat_gt (H^2 * slidingConstant)
  let L := max (4*l) n
  have hL : 4*l ≤ L := le_max_left _ _
  have h₀ := Weak.bound_pos H K M L
  refine ⟨Weak.bound H K M L,h₀,fun β s => ?_⟩
  have hb := in_band β.property
  have he : ∀ᶠ N : ℕ in atTop, ∀ i ≤ s, Peak β i → M < quotient β (2^i) →
      Remote.Uniform (in_band β.property).1.le K N l (2^i) := by
    refine (eventually_all_finite (Set.finite_Iic s)).mpr fun i _ => ?_
    by_cases hi : Peak β i ∧ M < quotient β (2^i)
    · exact (hp β i hi.1 hi.2).mono fun _ h _ _ => h
    exact Eventually.of_forall fun _ h h' => (hi ⟨h,h'⟩).elim
  filter_upwards [he] with N hn'
  intro d A c q h r₀ g
  rcases (r₀.nonneg none).eq_or_lt with hz|hz
  · rw [fixed_zero _ hz.symm (by simp),zero_mul]
    exact mul_nonneg h₀.le (sum_nonneg fun _ _ => response_nonneg ..)
  exact (local_step (β := β) (q := q) h).select (local_arm (β := β) h r₀ (fun r hr => hc β hb r hr N))
    ((on_peak h r₀ hz hn' (by omega)).weaken hL)
    hb (zero_lt_one.trans_le hH) hK.le hM (by omega)
    (hn.le.trans (Nat.cast_le.mpr (le_max_right _ _))) le_rfl h.recover

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Depletion
end
