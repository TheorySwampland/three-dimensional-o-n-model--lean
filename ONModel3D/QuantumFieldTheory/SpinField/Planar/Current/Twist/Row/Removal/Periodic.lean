module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

/-! The periodic field test is a test on every translated chart of
the periodic graph. Only the test box must be smaller than the period.
The same coordinate map can therefore be used by the entrance plan. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal

open NonGaussian Threshold StatisticalMechanics
open PhaseDiagram.Threshold (Side Cube)
open Scaling.Thermal.Length
open Region (position place place_position position_place position_step
  place_mem place_add mem_iff Uniform)
open Weak (ghost level reach target)
open scoped ENNReal

variable {P : Side} {S : Finset (Cube P)} {o x : Cube P}
    {N l s t L : ℕ} {K h v f : ℝ} {hh : 0 ≤ h} {q : Cube P → ℝ}

/-- A uniform torus test is valid in the coordinates of every local
frame, including frames recentered along an already revealed prefix. -/
theorem periodic_test (hu : Uniform P K l t) (hl : 3 ≤ l) (ht : 2*(l*t) < P.val)
    (N : ℕ) (o : Cube P) (S : Finset (Cube P)) :
    Remote.Test (Region.graph P) (fun i : ↥(box N) => place o i.val) S betaChi K l t := by
  intro w p hp q hq hQ hc y hy
  let c := place o w
  let π := fun i : ↥(box N) => place o i.val
  have he (i : Site) (hi : i ∈ box (l*t)) :
      π (Arrival.place N w i) = place c i := by
    unfold π c
    rw [Arrival.place_eq hc.room _ hi,add_comm,place_add]
  have hi (i : Site) (hi : i ∈ box (l*t)) :
      Arrival.cube w (l*t) (Arrival.place N w i) := by
    rwa [Arrival.cube,Arrival.place_eq hc.room _ hi,add_sub_cancel_left]
  have inside (i : Cube P) (hm : i ∈ ball (l*t) c) :
      π (Arrival.place N w (position c i)) = i :=
    (he _ (mem_iff.mp hm)).trans (place_position _ _)
  have coords (i : Cube P) (hm : i ∈ ball (l*t) c) :
      p i = position c i := by
    have h : p (π (Arrival.place N w (position c i))) =
        (Arrival.place N w (position c i)).val - w := hp.position _ (hi _ (mem_iff.mp hm))
    rwa [inside i hm,Arrival.place_eq hc.room _ (mem_iff.mp hm),add_sub_cancel_left] at h
  have back (i : Cube P) (hm : p i ∈ box (l*t)) : i ∈ ball (l*t) c := by
    have h : π (Arrival.place N w (p i)) = i := hp.recover i hm
    rw [← h,he _ hm]
    exact place_mem ht c hm
  have loc (m : ℕ) (hm : m ≤ l*t) :
      (fun i => p i ∈ box m) = (fun i => i ∈ ball m c) := by
    funext i
    apply propext
    constructor
    · intro h
      rw [coords _ (back _ (Critical.Cut.box_subset hm h))] at h
      exact mem_iff.mpr h
    · intro h
      rw [coords _ (ball_mono c hm h)]
      exact mem_iff.mp h
  have hS : Disjoint S (ball (l*t) c) := Finset.disjoint_left.mpr fun i hi hm =>
    hp.apart i hi ((coords i hm).symm ▸ mem_iff.mp hm)
  have hq' : Fresh (ball (l*t) c) q := by
    refine ⟨hq,hQ,fun i hm => ?_⟩
    rw [← inside i hm]
    exact hc.intact _ (hi _ (mem_iff.mp hm))
  have hy' : y ∉ ball (l*t) c := fun hm => hy ((coords y hm).symm ▸ mem_iff.mp hm)
  have h3 := Nat.mul_le_mul_right t hl
  have hm : Jump.mean (Region.graph P) q (π ∘ Arrival.place N w) (box (3*t)) y =
      Jump.mean (Region.graph P) q (place c) (box (3*t)) y := by
    unfold Jump.mean
    exact congrArg (· / ((box (3*t)).card:ℝ)) (Finset.sum_congr rfl fun i hit =>
      congrArg (Bridge.response (Region.graph P) q y) (he i (Critical.Cut.box_subset h3 hit)))
  rw [loc t (by omega),loc _ h3,hm]
  exact hu c S hS q hq' y hy'

theorem periodic_frame (hP : 2*(N+1) < P.val) (hS : Disjoint S (ball N o)) :
    Remote.Frame (Region.graph P) (fun i : ↥(box N) => place o i.val) S (position o) 0 N := by
  have h (i : ↥(box N)) : position o (place o i.val) = i.val - 0 := by
    rw [position_place (by omega : 2*N < P.val) o i.property,sub_zero]
  have hroom : ∀ y ∈ box N, (0:Site)+y ∈ box N := by simp
  refine ⟨fun i _ => h i, fun i _ => h i, ?_, ?_, position_step hP o, Remote.Located.injective ?_⟩
  · intro i hi
    rw [Arrival.place_eq hroom _ hi,zero_add,place_position]
  · exact fun i hi hv => Finset.disjoint_left.mp hS hi (mem_iff.mpr hv)
  intro i j he
  apply Subtype.ext
  simpa only [sub_zero] using (h i).symm.trans ((congrArg (position o) he).trans (h j))

theorem periodic_clear (hq : Fresh (ball N o) q) (hP : 2*N < P.val) :
    Linear.Clear (q ∘ fun i : ↥(box N) => place o i.val) 0 N := by
  refine ⟨fun i => hq.1 _,fun i => hq.2.1 _,fun i hi => ?_,fun i _ => ?_⟩
  · simpa using hi
  exact hq.2.2 _ (place_mem hP o i.property)

/-- A genuine field approach on a periodic graph is paid by the
ordinary row on that same periodic graph with the ghost radius erased. -/
theorem periodic_payment (a : Remote.Screen.Plan (position o) s t L)
    (hu : Uniform P K l t) (hl : 4 ≤ l) (hl' : l < L) (ht : 1 ≤ t)
    (hs : L*t ≤ s) (hL : 6 ≤ L) (hP : 2*(4*s+1) < P.val) (hK : 0 ≤ K)
    (hS : Disjoint S (ball (4*s) o)) (hq : Fresh (ball (4*s) o) q)
    (hx : x ∉ ball (3*s) o) (hv : 0 < v) (hv' : v ≤ 1)
    (hf : 0 < f) (hf' : f ≤ level betaChi t * Real.sqrt v)
    (hcap : ∀ i ∈ ball (3*s) o,
      Bridge.response (ghost (Region.graph P) S hh) (Source.table q v) (some i) none ≤ f)
    {A : ℝ≥0∞}
    (ha : a.Supply (ghost (Region.graph P) S hh) (Source.table q v) x A) :
    A * reach (ghost (Region.graph P) S hh) (Source.table q v) (some x) none
      (Source.physical fun i => i ∈ ball s o) ≤ ENNReal.ofReal (K*f / level betaChi t ^ 2) *
      a.expense (ghost (Region.graph P) S hh) (Source.table q v) x (place o) := by
  let π := fun i : ↥(box (4*s)) => place o i.val
  have ht' : 2*(l*t) < P.val := by
    have := (Nat.mul_le_mul_right t hl'.le).trans hs
    omega
  have hQ : Source.table q v ≤ 1 := by
    rintro (_|i)
    · exact hv'
    exact hq.2.1 i
  have hf₀ := periodic_test hu (by omega) ht' (4*s) o S
  have hb : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  have h₀ := a.pay hf₀ hb ht hK hl' hL hs (periodic_frame hP hS)
    (Source.table_nonneg hq.1 hv.le) hQ hv (periodic_clear hq (by omega))
    hf hf' (fun i hi => hcap i (mem_iff.mpr hi)) x (fun hi => hx (mem_iff.mpr hi)) ha
  have htgt : target (position o) 0 s = Source.physical fun i => i ∈ ball s o := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      change (position o i - 0 ∈ box s) = (i ∈ ball s o)
      exact propext (by rw [sub_zero,mem_iff])
  rw [htgt] at h₀
  have hroom : ∀ i ∈ box (3*s), (0:Site)+i ∈ box (4*s) :=
    fun i hi => by rw [zero_add]; exact Critical.Cut.box_subset (by omega) hi
  refine h₀.trans_eq (congrArg (_ * ·) ?_)
  unfold Remote.Screen.Plan.expense
  refine Finset.sum_congr rfl fun i hi => ?_
  have hp : (π ∘ Arrival.place (4*s) 0) i = place o i := by
    rw [Function.comp_apply]
    unfold π
    rw [Arrival.place_eq hroom i hi,zero_add]
  exact congrArg (fun y => Bridge.tested (ghost (Region.graph P) S hh)
    (Weak.erase * Source.table q v) (some x) (some y) (a.ordinary i)) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal

/-! The two thresholds are independent. A half-price witness at the
large radius can be charged against twice the small-radius price.
The comparison is uniform in the auxiliary periodic volume. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal

open NonGaussian Threshold StatisticalMechanics Filter
open PhaseDiagram.Threshold (Side Cube)
open Scaling.Thermal.Length
open Region (position place Uniform)
open Weak (ghost level reach)
open scoped ENNReal

variable {β Kₛ Kₜ U f F B : ℝ} {s t : ℕ}

theorem ratio {Y R : ℝ≥0∞}
    (hb : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hs : 1 ≤ s)
    (hk : 0 < Kₛ) (hK : 0 < Kₜ) (hU : 0 < U) (hB : 0 ≤ B) (hF : 0 ≤ F) (hf : 0 ≤ f)
    (hbad : Kₛ * F * f < Y.toReal * level β s ^ 2)
    (hpay : ENNReal.ofReal ((s:ℝ)/t * (t:ℝ)^3 / U) * Y ≤
      ENNReal.ofReal (Kₜ * f / level β t ^ 2) * R)
    (hr : R ≤ ENNReal.ofReal (B * ((box (3*s)).card * F))) :
    Kₛ / Kₜ ≤ 343 * U * ((t:ℝ)/s) * (X β s / X β t) * B := by
  have hx := positive hb t
  have h := Remote.Screen.paid (R := R) (δ := 0) (C := Kₜ/Kₛ) (B := B*U)
    hb ht hs (by positivity) hk.le hU (by positivity) hF hf hbad
    (by rw [div_mul_cancel₀ _ hk.ne']; exact hpay)
    (by rw [Real.rpow_zero,mul_one,mul_div_cancel_right₀ _ hU.ne']; exact hr)
  rw [add_zero,Real.rpow_one] at h
  calc
    _ = Kₛ / Kₜ / X β t * X β t := (div_mul_cancel₀ _ hx.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

variable {P : Side} {l : ℕ} {o x : Cube P} {S : Finset (Cube P)}
    {q : Cube P → ℝ} {h v : ℝ} {hh : 0 ≤ h}

theorem witness_ratio (a : Remote.Screen.Plan (position o) s t (l+2))
    (hu : Uniform P (2 * Region.price l t) l t)
    (hl : 4 ≤ l) (ht : 1 ≤ t) (hs : (l+2)*t ≤ s)
    (hslide : Critical.slidingConstant * t ≤ s) (hP : 2*(4*s+1) < P.val)
    (hS : Disjoint S (ball (l*s) o)) (hq : Fresh (ball (l*s) o) q)
    (hx : x ∉ ball (l*s) o) (hv : 0 < v) (hv' : v ≤ 1)
    (hf : 0 < f) (hf' : f ≤ level betaChi s * Real.sqrt v)
    (hcap : ∀ i ∈ ball (3*s) o,
      Bridge.response (ghost (Region.graph P) S hh) (Source.table q v) (some i) none ≤ f)
    (hbad : (Region.price l s + 1) / 2 * Jump.mean (Region.graph P) q (place o) (box (3*s)) x * f <
      (reach (ghost (Region.graph P) S hh) (Source.table q v) (some x) none
        (Source.physical fun i => i ∈ ball s o)).toReal * level betaChi s ^ 2)
    (hU : 0 < U) (hB : 0 ≤ B)
    (ha : a.Supply (ghost (Region.graph P) S hh) (Source.table q v) x
      (ENNReal.ofReal ((s:ℝ)/t * (t:ℝ)^3 / U)))
    (he : a.expense (ghost (Region.graph P) S hh) (Source.table q v) x (place o) ≤
      ENNReal.ofReal (B * ((box (3*s)).card * Jump.mean (Region.graph P) q (place o) (box (3*s)) x))) :
    Region.price l s / Region.price l t ≤ 1372 * U * ((t:ℝ)/s) * (X betaChi s / X betaChi t) * B := by
  have hb : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  have hts := (Nat.le_mul_of_pos_left t (by omega : 0 < l+2)).trans hs
  have hlevel : level betaChi s ≤ level betaChi t := by
    simpa only [one_mul] using Weak.level_slide hb ht hts
      (H := 1) (by simpa only [one_pow,one_mul] using hslide)
  have h4 := ball_mono o (Nat.mul_le_mul_right s hl)
  have h3 := ball_mono o (Nat.mul_le_mul_right s (by omega : 3 ≤ l))
  have hq' : Fresh (ball (4*s) o) q :=
    ⟨hq.1,hq.2.1,fun i hi => hq.2.2 _ (h4 hi)⟩
  have hl' : 1 ≤ l := by omega
  have hpt := zero_lt_one.trans_le (Region.price_ge hl' t)
  have hps := zero_lt_one.trans_le (Region.price_ge hl' s)
  have hpay := periodic_payment a hu hl (by omega) ht hs (by omega) hP
    (by positivity) (hS.mono_right h4) hq' (fun h => hx (h3 h)) hv hv' hf
    (hf'.trans (mul_le_mul_of_nonneg_right hlevel (Real.sqrt_nonneg _))) hcap ha
  have hm : 0 ≤ Jump.mean (Region.graph P) q (place o) (box (3*s)) x :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Bridge.response_nonneg ..) (by positivity)
  have hr := ratio hb ht (ht.trans hts)
    (Kₛ := (Region.price l s+1)/2) (Kₜ := 2*Region.price l t)
    (by positivity) (by positivity) hU hB hm hf.le hbad hpay he
  calc
    _ ≤ (Region.price l s+1) / Region.price l t :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hpt.le
    _ = 4 * (((Region.price l s+1)/2) / (2 * Region.price l t)) := by
      field_simp
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 4)
    _ = _ := by ring

/-- It is enough to supply one common plan in each sufficiently large
periodic volume. The witness supplies a strictly positive mean, and
the periodic pair comparison supplies the initial pointwise bound. -/
theorem price_ratio (hl : 4 ≤ l) (ht : 1 ≤ t) (hs : (l+2)*t ≤ s)
    (hslide : Critical.slidingConstant * t ≤ s) (hhigh : 1 < Region.price l s)
    (hU : 0 < U) (hB : 0 ≤ B)
    (hbudget : ∀ᶠ P : Side in atTop, 2*(l*s+1) < P.val →
      ∀ o : Cube P, ∀ q, Fresh (ball (l*s) o) q →
      Jump.full (Region.graph P) q (place o) betaChi s →
      ∀ x ∉ ball (l*s) o, 0 < Jump.mean (Region.graph P) q (place o) (box (3*s)) x →
      ∀ S, Disjoint S (ball (l*s) o) → ∀ h : ℝ, ∀ hh : 0 ≤ h, ∀ v : ℝ, 0 < v → v ≤ 1 →
      ∃ a : Remote.Screen.Plan (position o) s t (l+2),
        a.Supply (ghost (Region.graph P) S hh) (Source.table q v) x
          (ENNReal.ofReal ((s:ℝ)/t * (t:ℝ)^3 / U)) ∧
        a.expense (ghost (Region.graph P) S hh) (Source.table q v) x (place o) ≤
          ENNReal.ofReal (B * ((box (3*s)).card * Jump.mean (Region.graph P) q (place o) (box (3*s)) x))) :
    Region.price l s / Region.price l t ≤ 1372 * U * ((t:ℝ)/s) * (X betaChi s / X betaChi t) * B := by
  have hl' : 1 ≤ l := by omega
  have hsize : ∀ᶠ P : Side in atTop, 2*(l*s+1) < P.val :=
    Susceptibility.Kernel.tendsto_side.eventually (eventually_gt_atTop _)
  obtain ⟨P,hW,hp,hu,hfull,h₀⟩ := ((Region.half_witness hl' hhigh).and_eventually
    (hsize.and ((Region.twice hl' t).and ((Region.eventual_full s).and hbudget)))).exists
  obtain ⟨o,S,hS,q,hq,x,hx,hm,h,hh,v,hv,hv',f,hf,hf',hcap,hbad⟩ := hW
  obtain ⟨a,ha,he⟩ := h₀ hp o q hq (hfull o q hq.2.1) x hx hm S hS h hh v hv hv'
  have hp' : 2*(4*s+1) < P.val := by
    have := Nat.mul_le_mul_right s hl
    omega
  exact witness_ratio a hu hl ht hs hslide hp' hS hq hx hv hv' hf hf' hcap hbad hU hB ha he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal
