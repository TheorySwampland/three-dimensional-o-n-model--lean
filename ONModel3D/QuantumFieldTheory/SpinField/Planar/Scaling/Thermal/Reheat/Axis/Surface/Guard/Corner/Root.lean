module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Cell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Each end uses its own calibrated profile. The noisy readings
from the inner scale are pinned in the outer prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Corner

open MeasureTheory Finset StatisticalMechanics PhaseDiagram
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian (betaChi boxSum)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (coord coord_cont observedSites mem_observedSites)
open Thermal.Dose (arm)
open Detect (Row)
open Equator.Window
open Equator.Window.Bridge (Channel hidden in_cube outside apart split_cubes center_mem expense)
open Equator.Window.Prediction (Profile)
open Equator.Arm.Opening.Guard.Corner (moment_const prediction_test Local Place second roots_apart first_cut second_cut
  cube_free unit_part)

variable {β : ℝ}

section

variable {Λ : Finset Site} {C ν : ℝ} {G : ℕ → ℝ} {n : ℕ} {a : ↥Λ} {D : Finset ↥Λ}
    {K L : Type} [Fintype K] [Fintype L]

/-- A table read entirely at pinned sites is dropped from a prediction. -/
theorem drop (hβ : β ∈ Set.Icc (0:ℝ) betaChi) (A : Channel ↥Λ K) (B : Channel ↥Λ L) (hA : ∀ k, A.atSite k ∈ D)
    (ξ : Pattern 2 Λ) (i : Fin 2) (a : ↥Λ) (p : ℕ) :
    Equator.Window.Prediction.moment (hidden (freeGraph hβ.1 Λ) D ξ).toMeasure
        ((A.join B).input D ξ) (fun η => coord i a (splice D η ξ)) p =
      Equator.Window.Prediction.moment (hidden (freeGraph hβ.1 Λ) D ξ).toMeasure
        (B.input D ξ) (fun η => coord i a (splice D η ξ)) p := by
  rw [A.join_input]
  refine moment_const _ (A.input_cont D ξ).measurable (B.input_cont D ξ).measurable
    (u := A.signal ξ) (fun η => ?_) (prediction_test i a D ξ) p
  funext k
  simp only [Channel.input,Channel.signal,coord,splice,ite_eq_left (hA k)]

/-- One spin in an unpinned cube with moderate readings. -/
theorem single (hβ : β ∈ Set.Icc (0:ℝ) betaChi) (h : Profile G C ν) (ha : ∀ t : ℕ, arm β (box t) 0 ≤ G t)
    (A : Channel ↥Λ K) (hn : move a.val (box (n+1)) ⊆ Λ)
    (hD : ∀ y ∈ D, y.val ∉ move a.val (box n)) (hA : ∀ k, 0 ≤ A.amp k)
    (hp : ∀ z, A.price z ≤ Profile.precision G C ν n) (i : Fin 2) :
    A.estimate (freeGraph hβ.1 Λ) D (coord i a) 16 ≤ (4 * C * G n)^16 := by
  refine A.estimate_bound _ _ (by decide : Even 16) (coord_cont i a)
    (Channel.coord_bound i a) fun ξ => ?_
  exact Detect.Window.Prediction.single hβ h ha A D ξ hn hD hA hp i

/-- The same bound with two further tables of arbitrary precision at pinned sites. -/
theorem single_drop (hβ : β ∈ Set.Icc (0:ℝ) betaChi) {K' : Type} [Fintype K'] (h : Profile G C ν)
    (ha : ∀ t : ℕ, arm β (box t) 0 ≤ G t)
    (A : Channel ↥Λ K) (B : Channel ↥Λ K') (E : Channel ↥Λ L)
    (hA : ∀ k, A.atSite k ∈ D) (hB : ∀ k, B.atSite k ∈ D)
    (hn : move a.val (box (n+1)) ⊆ Λ)
    (hD : ∀ y ∈ D, y.val ∉ move a.val (box n)) (hE : ∀ k, 0 ≤ E.amp k)
    (hp : ∀ z, E.price z ≤ Profile.precision G C ν n) (i : Fin 2) :
    (A.join (B.join E)).estimate (freeGraph hβ.1 Λ) D (coord i a) 16 ≤
      (4 * C * G n)^16 := by
  refine Channel.estimate_bound _ _ _ (by decide : Even 16) (coord_cont i a)
    (Channel.coord_bound i a) fun ξ => ?_
  rw [drop hβ A (B.join E) hA,drop hβ B E hB]
  exact Detect.Window.Prediction.single hβ h ha E D ξ hn hD hE hp i

end

variable {C D ν M c X : ℝ} {G G' : ℕ → ℝ} {m r q : ℕ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {Λ S : Finset Site} {o : Site} {K L R : Type} [Fintype K] [Fintype L] [Fintype R]

/-- The covariance of the two roots, with the inner readings A₁ and the
outer readings A₂. The base table is read at pinned sites. -/
theorem roots (hμ : Row β μ) (h : Profile G C ν) (h' : Profile G' C ν)
    (ha : ∀ t : ℕ, arm β (box t) 0 ≤ G t) (ha' : ∀ t : ℕ, arm β (box t) 0 ≤ G' t)
    (hg : boxSum μ q ≤ ((q:ℝ)+1)^3 * G' q^2)
    (hr : m ≤ r) (hq : 8*r ≤ q) (hm : Local D C ν M c m) (hv : move o (box (4*q)) ⊆ Λ)
    (B : Channel ↥Λ K) (A₁ : Channel ↥Λ L) (A₂ : Channel ↥Λ R)
    (hB : ∀ k, (B.atSite k).val ∈ S) (hA : ∀ k, (A₁.atSite k).val ∈ move o (box (2*r)))
    (h₀ : ∀ k, 0 ≤ (B.join (A₁.join A₂)).amp k) (h₂ : ∀ k, 0 ≤ A₂.amp k)
    (hp : ∀ z, (B.join (A₁.join A₂)).price z ≤ Profile.precision G C ν (r/m))
    (hp' : ∀ z, A₂.price z ≤ Profile.precision G' C ν (q/m))
    (a b : ↥Λ) (hx : Place S o r q c a.val b.val) (i j : Fin 2) {u : ℝ} (hu : 0 < u) :
    (B.join (A₁.join A₂)).moment (freeGraph hμ.pos.le Λ) (observedSites Λ S) i j a b 2 ≤
      G r^2 * G' q^2 * (256 * expense C m^2 * u * (G' q / G r) + second C m / u^6) := by
  have hm₁ : 1 ≤ m := by have := hm.eight; omega
  have hr₁ : 1 ≤ r := by omega
  have hq₁ : 1 ≤ q := by omega
  have hC := zero_lt_one.trans_le h.one
  have hs := h.pos r
  have ht := h'.pos q
  let A := B.join (A₁.join A₂)
  let g := freeGraph hμ.pos.le Λ
  let U := move a.val (box (r/m))
  let V := move b.val (box (q/m))
  let T := Equator.Window.Bridge.outside Λ U V
  obtain ⟨hd,hz⟩ := roots_apart hr₁ hq hm.eight hx
  have hsub : observedSites Λ S ⊆ T := Equator.Window.Bridge.outside_subset
    (cube_free hr₁ hm₁ hm.gap hx.free) (cube_free hq₁ hm₁ hm.gap hx.clear)
  have hsplit := split_cubes hμ.pos.le Λ (X := U) (Y := V)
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
  have hpow {G : ℕ → ℝ} (h : Profile G C ν) (t : ℕ) : (4 * C * G (t/m))^16 ≤ ((4 * C^2 * m * G t)^8)^2 := by
    have := h.pos (t/m)
    rw [← pow_mul]
    exact pow_le_pow_left₀ (by positivity) (unit_part h hm₁) 16
  have hin : A.estimate g T (coord i a) 16 ≤ ((4 * C^2 * m * G r)^8)^2 :=
    (single ⟨hμ.pos.le,hμ.le⟩ h ha A hnU (fun _ hy => (mem_filter.mp hy).2.1) h₀ hp i).trans (hpow h r)
  have hout : A.estimate g T (coord j b) 16 ≤ ((4 * C^2 * m * G' q)^8)^2 := by
    let W := Equator.Window.Bridge.outside Λ ∅ V
    have hw : T ⊆ W := fun z hz => mem_filter.mpr
      ⟨mem_univ _,notMem_empty _,(mem_filter.mp hz).2.2⟩
    refine (A.estimate_mono g T hw (by decide : Even 16)
      (NonGaussian.Bridge.Prediction.coord_cont j b) (Channel.coord_bound j b)).trans ?_
    refine (single_drop ⟨hμ.pos.le,hμ.le⟩ h' ha' B A₁ A₂ (fun k => hw (hsub ((mem_observedSites ..).mpr (hB k))))
      (fun k => mem_filter.mpr ⟨mem_univ _,notMem_empty _,fun hk => ?_⟩) hnV
      (fun _ hy => (mem_filter.mp hy).2.2) h₂ hp' j).trans (hpow h' q)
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
  have hfar := Detect.Window.Bridge.separated_response hμ h' hq₁ hg (by have := hm.eight; omega)
    hm.cost (b.val - a.val) hz
  have h₁ := first_cut A g (observedSites Λ S) i j a b
    ((hμ.response_le_twoPoint le_rfl a b).trans hfar)
  have hH : 0 < u * G r * G' q := by positivity
  refine (second_cut A g (observedSites Λ S) i j a b hH).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ hH.le)
    (div_le_div_of_nonneg_right h₈ (by positivity))).trans_eq ?_
  unfold second
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Corner
end
