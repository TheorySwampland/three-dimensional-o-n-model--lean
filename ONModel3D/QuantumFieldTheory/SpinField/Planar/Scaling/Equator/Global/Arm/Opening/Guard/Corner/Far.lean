module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner.Truncate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Two spins near the origin at different scales. Each has its own local
cube, of radius a fixed fraction of its scale and free of the exact record.
The precise readings at the small scale do not enter the prediction at the
large scale, since they are pinned there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Corner

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (boxSum betaChi twoPoint)
open NonGaussian.Threshold (betaChi_pos boxSum_pos boxSum_mono)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (coord observedSites mem_observedSites)
open Thermal.Dose (arm)
open Window
open Window.Ramp (Panel)
open Window.Bridge (Channel Calibration panel in_cube outside apart split_cubes center_mem expense)
open Window.Prediction (Profile)

variable {C D ν M E : ℝ} {G : ℕ → ℝ} {m r q : ℕ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)}

theorem precision_part (h : Profile G C ν) (hm : 1 ≤ m) (hr : m ≤ r) (hE : 0 ≤ E)
    (hs : 2 * E * C^2 ≤ Profile.tolerance C ν * m) :
    E / (((r:ℝ)+1)^3 * G r^2) ≤ Profile.precision G C ν (r/m) := by
  let s := r/m
  have ht : 0 < (m:ℝ) := by exact_mod_cast hm
  have hr' := h.pos r
  have hu := h.pos s
  have hp : (1:ℝ) ≤ s := by exact_mod_cast (Nat.div_pos hr hm : 0 < r/m)
  have he : ((s:ℝ)+1) / ((r:ℝ)+1) ≤ 2/(m:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) ht]
    have hsm : (s:ℝ) * m ≤ r := by exact_mod_cast Nat.div_mul_le_self r m
    linarith only [hsm,mul_le_mul_of_nonneg_right hp ht.le]
  have hmul := h.scale (show s ≤ r from Nat.div_le_self r m)
  unfold Profile.precision
  rw [div_le_div_iff₀ (by positivity) (by have := h.pos (r/m); positivity)]
  refine (mul_le_mul_of_nonneg_left hmul hE).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (sq_nonneg C)) hE).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ ht]
  linarith only [hs]

theorem unit_part (h : Profile G C ν) (hm : 1 ≤ m) : 4 * C * G (r/m) ≤ 4 * C^2 * m * G r := by
  have hu := h.fixed (s := r/m) (t := r) (m := m) (Nat.div_le_self r m)
    (by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _))
  have hc := zero_lt_one.trans_le h.one
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring)

/-- Requirements on the ratio m between a scale and the radius of its local cube. -/
structure Local (D C ν M c : ℝ) (m : ℕ) : Prop where
  eight : 8 ≤ m
  cost : Critical.pointDecayConstant ≤ m
  gap : 1 < c * m
  small : 2 * (4 * M * D^2) * C^2 ≤ Profile.tolerance C ν * m

def second (C : ℝ) (m : ℕ) := 256 * ((4 * C^2 * (m:ℝ))^8)^2

/-- Positions of the two roots and of the exact record. -/
structure Place (S : Finset Site) (o : Site) (r q : ℕ) (c : ℝ) (x y : Site) : Prop where
  inner : x ∈ move o (box (2*r))
  outer : y ∈ move o (box (2*q))
  beyond : y ∉ move o (box q)
  free : ∀ z ∈ S, c * r ≤ ‖x - z‖
  clear : ∀ z ∈ S, c * q ≤ ‖y - z‖

theorem cube_free {S : Finset Site} {x : Site} {c : ℝ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hc : 1 < c * m) (h : ∀ z ∈ S, c * r ≤ ‖x - z‖) : Disjoint S (move x (box (r/m))) := by
  refine disjoint_left.mpr fun z hz hx => ?_
  have hi := in_cube.mp hx
  rw [dist_comm,dist_eq_norm] at hi
  have ht : 0 < (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hd : ((r/m : ℕ) : ℝ) * m ≤ r := by exact_mod_cast Nat.div_mul_le_self r m
  have hb := mul_le_mul_of_nonneg_right ((h z hz).trans hi) ht.le
  have hl := mul_lt_mul_of_pos_right hc hp
  linarith only [hd,hb,hl]

variable {Λ S : Finset Site} {o : Site} {c X : ℝ} {K L R : Type}
    [Fintype K] [Fintype L] [Fintype R]

theorem roots_apart {x y : Site} (hr : 1 ≤ r) (hq : 8*r ≤ q) (hm : 8 ≤ m)
    (h : Place S o r q c x y) :
    ((r/m : ℕ) : ℝ) + 1 + ((q/m : ℕ) : ℝ) < dist x y ∧ (q:ℝ) ≤ m * ‖y - x‖ := by
  have hx := in_cube.mp h.inner
  have hy : (q:ℝ) < dist y o := lt_of_not_ge (mt in_cube.mpr h.beyond)
  have ht := dist_triangle y x o
  rw [dist_comm y x] at ht
  push_cast at hx
  have h₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h₂ : 8*(r:ℝ) ≤ q := by exact_mod_cast hq
  have h₃ : (8:ℝ) ≤ m := by exact_mod_cast hm
  have hn (t : ℕ) : 8 * ((t/m : ℕ) : ℝ) ≤ t := by
    have he : 8 * (t/m) ≤ t := (Nat.mul_le_mul_right _ hm).trans (Nat.mul_div_le t m)
    exact_mod_cast he
  refine ⟨by linarith only [hx,hy,ht,h₁,h₂,hn r,hn q],?_⟩
  rw [← dist_eq_norm,dist_comm]
  have hp := mul_le_mul_of_nonneg_right h₃ (dist_nonneg (x := x) (y := y))
  linarith only [hx,hy,ht,h₁,h₂,hp]

/-- The covariance of the two roots, with the inner readings A₁ and the
outer readings A₂. The base table is read at pinned sites. -/
theorem roots (hμ : IsFreeBoundaryState betaChi μ) (h : Profile G C ν)
    (ha : ∀ t : ℕ, arm betaChi (box t) 0 ≤ G t)
    (hg : boxSum μ q ≤ ((q:ℝ)+1)^3 * G q^2)
    (hr : m ≤ r) (hq : 8*r ≤ q) (hm : Local D C ν M c m) (hv : move o (box (4*q)) ⊆ Λ)
    (B : Channel ↥Λ K) (A₁ : Channel ↥Λ L) (A₂ : Channel ↥Λ R)
    (hB : ∀ k, (B.atSite k).val ∈ S) (hA : ∀ k, (A₁.atSite k).val ∈ move o (box (2*r)))
    (h₀ : ∀ k, 0 ≤ (B.join (A₁.join A₂)).amp k) (h₂ : ∀ k, 0 ≤ A₂.amp k)
    (hp : ∀ z, (B.join (A₁.join A₂)).price z ≤ Profile.precision G C ν (r/m))
    (hp' : ∀ z, A₂.price z ≤ Profile.precision G C ν (q/m))
    (a b : ↥Λ) (hx : Place S o r q c a.val b.val) (i j : Fin 2) {u : ℝ} (hu : 0 < u) :
    (B.join (A₁.join A₂)).moment (freeGraph betaChi_pos.le Λ) (observedSites Λ S) i j a b 2 ≤
      G r^2 * G q^2 * (256 * expense C m^2 * u * (G q / G r) + second C m / u^6) := by
  have hm₁ : 1 ≤ m := by have := hm.eight; omega
  have hr₁ : 1 ≤ r := by omega
  have hq₁ : 1 ≤ q := by omega
  have hC := zero_lt_one.trans_le h.one
  have hs := h.pos r
  have ht := h.pos q
  let A := B.join (A₁.join A₂)
  let g := freeGraph betaChi_pos.le Λ
  let U := move a.val (box (r/m))
  let V := move b.val (box (q/m))
  let T := outside Λ U V
  obtain ⟨hd,hz⟩ := roots_apart hr₁ hq hm.eight hx
  have hsub : observedSites Λ S ⊆ T := Window.Bridge.outside_subset
    (cube_free hr₁ hm₁ hm.gap hx.free) (cube_free hq₁ hm₁ hm.gap hx.clear)
  have hsplit := split_cubes betaChi_pos.le Λ (X := U) (Y := V)
    fun _ hu _ hv => apart hd hu hv
  have haU : a ∈ observedSites Λ U := (mem_observedSites ..).mpr (center_mem ..)
  have hbU : b ∉ observedSites Λ U := fun he => by
    have hh := apart hd ((mem_observedSites ..).mp he) (center_mem b.val (q/m))
    exact hh.not_ge (by rw [dist_self]; exact zero_le_one)
  have hrq : (r:ℝ) ≤ q := by exact_mod_cast (show r ≤ q by omega)
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq₁
  have hn (t : ℕ) : ((t/m : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.div_le_self t m
  have hnU : move a.val (box (r/m+1)) ⊆ Λ := fun z hz => hv (in_cube.mpr (by
    have h₁ := in_cube.mp hz
    have h₂ := in_cube.mp hx.inner
    have h₃ : 8*(r:ℝ) ≤ q := by exact_mod_cast hq
    push_cast at h₁ h₂ ⊢
    linarith only [dist_triangle z a.val o,h₁,h₂,h₃,hn r,hq']))
  have hnV : move b.val (box (q/m+1)) ⊆ Λ := fun z hz => hv (in_cube.mpr (by
    have h₁ := in_cube.mp hz
    have h₂ := in_cube.mp hx.outer
    push_cast at h₁ h₂ ⊢
    linarith only [dist_triangle z b.val o,h₁,h₂,hn q,hq']))
  have hpow (t : ℕ) : (4 * C * G (t/m))^16 ≤ ((4 * C^2 * m * G t)^8)^2 := by
    have := h.pos (t/m)
    rw [← pow_mul]
    exact pow_le_pow_left₀ (by positivity) (unit_part h hm₁) 16
  have hin : A.estimate g T (coord i a) 16 ≤ ((4 * C^2 * m * G r)^8)^2 :=
    (single h ha A hnU (fun _ hy => (mem_filter.mp hy).2.1) h₀ hp i).trans (hpow r)
  have hout : A.estimate g T (coord j b) 16 ≤ ((4 * C^2 * m * G q)^8)^2 := by
    let W := outside Λ ∅ V
    have hw : T ⊆ W := fun z hz => mem_filter.mpr
      ⟨mem_univ _,notMem_empty _,(mem_filter.mp hz).2.2⟩
    refine (A.estimate_mono g T hw (by decide : Even 16)
      (NonGaussian.Bridge.Prediction.coord_cont j b) (Channel.coord_bound j b)).trans ?_
    refine (single_drop h ha B A₁ A₂ (fun k => hw (hsub ((mem_observedSites ..).mpr (hB k))))
      (fun k => mem_filter.mpr ⟨mem_univ _,notMem_empty _,fun hk => ?_⟩) hnV
      (fun _ hy => (mem_filter.mp hy).2.2) h₂ hp' j).trans (hpow q)
    have h₁ := in_cube.mp hk
    have h₂ := in_cube.mp (hA k)
    have h₃ : (q:ℝ) < dist b.val o := lt_of_not_ge (mt in_cube.mpr hx.beyond)
    have h₄ : 8*(r:ℝ) ≤ q := by exact_mod_cast hq
    have h₅ : 8 * ((q/m : ℕ) : ℝ) ≤ q := by
      have he : 8 * (q/m) ≤ q := (Nat.mul_le_mul_right _ hm.eight).trans (Nat.mul_div_le q m)
      exact_mod_cast he
    push_cast at h₂
    rw [dist_comm] at h₁
    linarith only [dist_triangle b.val (A₁.atSite k).val o,h₁,h₂,h₃,h₄,h₅,hq']
  have h₈ := A.two_roots g (observedSites Λ S) hsub hsplit haU hbU (by positivity) (by positivity)
    hin hout
  have hfar := Window.Bridge.separated_response hμ h hq₁ hg (by have := hm.eight; omega)
    hm.cost (b.val - a.val) hz
  have h₁ := first_cut A g (observedSites Λ S) i j a b
    ((NonGaussian.Bridge.response_le_twoPoint hμ le_rfl a b).trans hfar)
  have hH : 0 < u * G r * G q := by positivity
  refine (second_cut A g (observedSites Λ S) i j a b hH).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ hH.le)
    (div_le_div_of_nonneg_right h₈ (by positivity))).trans_eq ?_
  unfold second
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Corner
end
