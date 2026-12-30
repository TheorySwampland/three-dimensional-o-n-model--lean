module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Channel.Scale
import Mathlib.Tactic.Linarith

/-! A report seen from another cell. Its local estimates are those of the
original report at the shifted cells, for every size of the record that
contains the neighborhood. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (tile center width mark)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Sensor (rows LocalWord pad)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {c : Site} {L n m : ℕ}

/-- The same report with the cell u as its origin. -/
@[expose] def moved (P : Sensor A c L) (u : Site) : Sensor A (center c L u) L where
  read σ i := P.read σ (u+i)
  measurable i a := P.measurable (u+i) a
  support i a := by
    rw [tile_shift]
    exact P.support (u+i) a

theorem near_box {v i : Site} (hn : 4 ≤ n) (hv : v ∈ domain n) (hi : i ∈ move v (box 3)) :
    i ∈ box n := by
  rw [Critical.mem_box_norm]
  have h₁ := (Critical.mem_box_norm (x := v) (r := n-4)).mp hv
  have h₂ := (Block.mem_move_box v i 3).mp hi
  have h₃ : ((n-4 : ℕ):ℝ) = (n:ℝ)-4 := by
    rw [Nat.cast_sub hn]
    norm_num
  have h₄ := norm_add_le (i-v) v
  rw [sub_add_cancel] at h₄
  rw [h₃] at h₁
  norm_num at h₂
  linarith only [h₁,h₂,h₄]

private def rowEquiv (u i : Site) (h₀ : ∀ j ∈ move i (box 3), j ∈ box m)
    (h : ∀ j ∈ move (u+i) (box 3), j ∈ box n) : ↥(rows m i) ≃ ↥(rows n (u+i)) where
  toFun j := ⟨⟨u+j.val.val,h _ (by
      rw [Block.mem_move_box,add_sub_add_left_eq_sub,← Block.mem_move_box]
      exact (Finset.mem_filter.mp j.property).2)⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [Block.mem_move_box,add_sub_add_left_eq_sub,← Block.mem_move_box]
      exact (Finset.mem_filter.mp j.property).2⟩⟩
  invFun j := ⟨⟨-u+j.val.val,h₀ _ (by
      have := (Finset.mem_filter.mp j.property).2
      rw [Block.mem_move_box] at this ⊢
      rwa [show -u+j.val.val-i = j.val.val-(u+i) by abel])⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      have := (Finset.mem_filter.mp j.property).2
      rw [Block.mem_move_box] at this ⊢
      rwa [show -u+j.val.val-i = j.val.val-(u+i) by abel]⟩⟩
  left_inv j := Subtype.ext (Subtype.ext (neg_add_cancel_left u j.val.val))
  right_inv j := Subtype.ext (Subtype.ext (add_neg_cancel_left u j.val.val))

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem average_moved (P : Sensor A c L) (u i : Site) (h₀ : ∀ j ∈ move i (box 3), j ∈ box m)
    (h : ∀ j ∈ move (u+i) (box 3), j ∈ box n) (σ : Ω) :
    (moved P u).average m i σ = P.average n (u+i) σ := by
  obtain ⟨a⟩ := (P.read σ 0).nonempty
  rw [Recovery.Letter.Sensor.average_slice _ a,Recovery.Letter.Sensor.average_slice _ a]
  let e := rowEquiv u i h₀ h
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl A)) _ _ fun w => ?_
  have hl (τ : Ω) : Posterior.likelihood ((moved P u).restricted (pad a w) i) 0 τ =
      Posterior.likelihood (P.restricted (pad a (e.arrowCongr (Equiv.refl A) w)) (u+i)) 0 τ := by
    rw [Recovery.Letter.Sensor.likelihood_slice,Recovery.Letter.Sensor.likelihood_slice]
    refine Fintype.prod_equiv e _ _ fun j => ?_
    change ((moved P u).read τ j.val.val).mass (w j) =
      (P.read τ (u+j.val.val)).mass (w (e.symm (e j)))
    rw [e.symm_apply_apply]
    rfl
  refine congrArg₂ (· * ·) (hl σ) (congrFun ?_ σ)
  refine (mark_shift _ _ _ c L u i).trans ?_
  exact Recovery.Letter.Channel.mark_eq c L (u+i) _ _ _ _ one_pos fun τ => by rw [one_mul,hl τ]

/-- The local estimate holds at every cell inside every record. -/
@[expose] def Everywhere (P : Sensor A c L) (δ : ℝ) : Prop := ∀ n, 4 ≤ n → P.Small n (domain n) δ

theorem Everywhere.moved {P : Sensor A c L} {δ : ℝ} (h : Everywhere P δ) (u : Site) :
    Everywhere (Ladder.moved P u) δ := by
  intro n hn i hi
  obtain ⟨k,hk⟩ := exists_nat_ge ‖u+i‖
  have hv : u+i ∈ domain (k+4) := by
    change u+i ∈ box (k+4-4)
    rw [Nat.add_sub_cancel]
    exact Critical.mem_box_norm.mpr hk
  refine le_trans (le_of_eq ?_) (h (k+4) (Nat.le_add_left 4 k) (u+i) hv)
  rw [center_shift]
  exact integral_congr_ae (ae_of_all _ (average_moved P u i (fun j => near_box hn hi)
    fun j => near_box (Nat.le_add_left 4 k) hv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
