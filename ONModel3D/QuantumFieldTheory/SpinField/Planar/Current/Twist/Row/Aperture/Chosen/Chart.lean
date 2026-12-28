module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Definition

/-! Embedding a fixed macroscopic window into one dyadic panel. The extra
vertex witnesses readiness of the free box. The marked bridge can start at
any site of the endpoint window, independently of that vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen

open MeasureTheory Filter NonGaussian Threshold Bridge Bridge.Chain
open Long.Cone Long.Cone.Calm
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open scoped ENNReal Classical

variable {ν : Law} {V : Annulus} {N j v : ℕ} {p A : ℝ}

open Prediction (region observedSites mem_region)
open Relative.Probe (frame_inside frame_outside)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

def chart (a : ↥(box N)) : State.Arrival where
  box := box N
  o := 0
  a := a
  q := 1

theorem box_in {s t : ℕ} (h : s ≤ t) : box s ⊆ box t := by
  intro x hx
  rw [Critical.mem_box_norm] at hx ⊢
  exact hx.trans (Nat.cast_le.mpr h)

theorem box_room (V : Annulus) (j : ℕ) : (V.C+2)*2^j ≤ 2^(j+depth V) := by
  rw [pow_add,mul_comm (V.C+2)]
  exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)

theorem mark_ball (a : ↥(box N)) {x : ↥(box N)} (hx : x.val ∈ Contact.region V j) :
    x ∈ ball (chart a) (j+depth V) 4 := by
  refine mem_ball.mpr ((State.Arrival.place_le ?_).trans (by norm_num))
  change x.val - 0 ∈ box _
  rw [sub_zero]
  exact box_in (box_room V j) hx

theorem end_panel (a : ↥(box N)) (hj : j ≤ v) (x : ↥(box N)) :
    ends j x ≤ ENNReal.ofReal 1 * Adaptive.onPanel (chart a) v x := by
  rw [ENNReal.ofReal_one,one_mul]
  by_cases hx : x.val ∈ box (2^j)
  · have hx' : x ∈ (chart a).panel v := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,frame_inside _ _ ?_⟩
      change x.val ∈ region 0 _
      rw [mem_region,sub_zero]
      exact box_in ((Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans
        (Nat.le_mul_of_pos_left _ (by decide))) hx
    rw [ends,weight,ite_eq_left hx]
    unfold Adaptive.onPanel
    split
    · exact le_rfl
    · exact False.elim (by rename_i hn; exact hn hx')
  simp [ends,weight,hx]

theorem fit (hν : IsFreeBoundaryState betaChi ν) (hr : Adaptive.Record ν p A v)
    (hv : 3 ≤ v) : ∀ᶠ N : ℕ in atTop, ∃ a : ↥(box N), Fit ν p A 16 (chart a) v := by
  obtain ⟨L,hL⟩ := Prediction.shrink hν
  let R := 16*2^v + 1
  filter_upwards [eventually_ge_atTop (L * R)] with N hN
  have hRN : R ≤ N := (Nat.le_mul_of_pos_left R
    (show 0 < L by have := hL.1; omega)).trans hN
  have hzero (t : ℕ) : (0:Site) ∈ box t := Critical.mem_box_norm.mpr (by simp)
  have inside : region 0 (L*R) ⊆ box N := by
    intro x hx
    rw [mem_region,sub_zero] at hx
    exact box_in hN hx
  let x : Site := fun _ => R
  have hx : x ∈ box R := (box_mem_iff _ _).mpr fun _ => ⟨by change - (R:ℤ) ≤ ↑R; omega,le_rfl⟩
  let a : ↥(box N) := ⟨x,box_in hRN hx⟩
  let b : ↥(box N) := ⟨0,hzero N⟩
  have hb : b ∈ (chart a).panel v := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,frame_inside _ _ ?_⟩
    change (0:Site) ∈ region 0 _
    rw [mem_region,sub_zero]
    exact hzero _
  have hp : 0 < response (graph N) 1 a b :=
    (half_pos (twoPoint_pos hν _)).trans_le
      (hL.residual hν (show 0 < R by omega) inside zero_le_one (fun _ _ => rfl)
        (by change x - 0 ∈ box R; rwa [sub_zero])
        (by change (0:Site) - 0 ∈ box R; rw [sub_zero]; exact hzero _))
  refine ⟨a,⟨⟨hzero N,?_,fun _ => zero_le_one,le_rfl,fun _ _ => rfl⟩,?_,?_⟩,?_,hr,hv⟩
  · intro y hy
    change y ∈ region 0 _ at hy
    rw [mem_region,sub_zero] at hy
    exact box_in (show 16*2^v ≤ N by omega) hy
  · change x ∉ region 0 _
    rw [mem_region,sub_zero,box_mem_iff]
    intro h
    have hh : (R:ℤ) ≤ ↑(16*2^v:ℕ) := (h 0).2
    omega
  · exact hp.trans_le (Finset.single_le_sum
      (f := fun y => response (graph N) 1 a y)
      (fun y _ => response_nonneg _ _ _ _) hb)
  · refine hL.pristine hν (show 0 < R by omega) inside zero_le_one (fun _ _ => rfl) ?_
    intro y hy
    exact box_in (show 16*2^v ≤ R by omega) (mem_region.mp
      (frame_outside _ _ (Finset.mem_filter.mp hy).2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen
