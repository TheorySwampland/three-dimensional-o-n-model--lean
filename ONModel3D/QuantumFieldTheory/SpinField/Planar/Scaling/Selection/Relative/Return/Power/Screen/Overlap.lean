module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen.Definition
import Mathlib.Tactic.Linarith

/-! Bounded overlap controls the local disclosure histories and
the total precision at each measured site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Screen

open Finset StatisticalMechanics Critical
open Scaling.Equator.Window.Ramp (Panel)
open Scaling.Equator.Window.Ramp.Shell (InBand Motion)
open Stress.Fixed.Construction.Mesh.Root.Block
open Recovery.Block
open Recovery.Block.Screen (clip)
open Recovery.Block.Height (Heights cap cap_ge slope_mem level level_mem panel middle)
open scoped Classical

variable {T U : Finset Site} {r n : ℕ} {L : ℝ} {c z : Site}

def nearby (T : Finset Site) (r : ℕ) (c : Site) : Finset Site :=
  T.filter fun a => ¬ Disjoint (move c (box r)) (move a (box (2*r)))

theorem nearby_subset (T : Finset Site) (r : ℕ) (c : Site) : nearby T r c ⊆ T :=
  filter_subset _ _

theorem nearby_card (hT : Cover.bounded T r) (c : Site) :
    (nearby T r c).card ≤ 343 := hT c

theorem near_history (hU : U ⊆ T) (c : Site) :
    Recovery.Block.Screen.region U r ∩ move c (box (2*r)) =
      Recovery.Block.Screen.region (U ∩ nearby T r c) r ∩ move c (box (2*r)) := by
  ext x
  simp only [mem_inter, Recovery.Block.Screen.region, mem_biUnion]
  constructor
  · rintro ⟨⟨a,ha,hx⟩,hc⟩
    exact ⟨⟨a,⟨ha,mem_filter.mpr ⟨hU ha,Cover.exchange hx hc⟩⟩,hx⟩,hc⟩
  · rintro ⟨⟨a,ha,hx⟩,hc⟩
    exact ⟨⟨a,ha.1,hx⟩,hc⟩

private theorem within_double {i : Fin n} (h : InBand c r (Band.start i) (Band.stop i) z) :
    z ∈ move c (box (2*r)) := by
  have hm : Band.main c r false i z := by simpa [Band.main, Band.unit] using h
  have hx := (Band.main_bounds hm).2
  simp [Band.unit] at hx
  have ha := mem_move (Λ := box (2*r)) c (z-c)
  rw [add_comm c, sub_add_cancel] at ha
  rw [ha, Critical.mem_box_norm]
  push_cast
  linarith only [hx, Nat.cast_nonneg (α := ℝ) r]

theorem weight_bound (hT : Cover.bounded T r) (hL : 0 ≤ L)
    (p : Heights T n) (z : Site) : Recovery.Block.Height.weight r L p z ∈ Set.Icc 0 (cap 343 n * L) := by
  let W : Finset (↥T) := univ.filter fun a => a.val ∈ nearby T r z
  have hW : W.card ≤ 343 := by
    calc
      W.card = (W.image Subtype.val).card := (card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (nearby T r z).card := card_le_card (by
        rintro _ hx
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp ha).2)
      _ ≤ 343 := nearby_card hT z
  let f (a : ↥T) := ∑ i, level (p a i) * Recovery.Block.Height.slope a.val r L z i
  have hz : z ∈ move z (box r) := Cover.mem_cube.mpr fun j => by
    have hr : 0 ≤ (r:ℤ) := Nat.cast_nonneg _
    omega
  have hz0 (a : ↥T) (ha : a ∉ W) : f a = 0 := by
    have hnear : a.val ∉ nearby T r z := fun h => ha (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hzero (i : Fin n) : Recovery.Block.Height.slope a.val r L z i = 0 := by
      unfold Recovery.Block.Height.slope
      refine ite_eq_right fun hi => hnear (mem_filter.mpr ⟨a.property,?_⟩)
      exact fun hdis => disjoint_left.mp hdis hz (within_double hi)
    simp only [f, hzero, mul_zero, sum_const_zero]
  constructor
  · exact sum_nonneg fun a _ => sum_nonneg fun i _ =>
      mul_nonneg (level_mem _).1 (slope_mem hL _ _ _ _).1
  · change (∑ a, f a) ≤ _
    rw [← sum_subset (subset_univ W) (fun a _ ha => hz0 a ha)]
    have hu (a : ↥T) (i : Fin n) : level (p a i) * Recovery.Block.Height.slope a.val r L z i ≤ L :=
      (mul_le_of_le_one_left (slope_mem hL _ _ _ _).1 (level_mem _).2).trans
        (slope_mem hL _ _ _ _).2
    refine (sum_le_sum fun a _ => sum_le_sum fun i _ => hu a i).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hW)
      (Nat.cast_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)) hL

theorem fits (hT : Cover.bounded T r) (hL : 0 ≤ L) (p : Heights T n) :
    (panel r L p).Fits (Recovery.Block.Screen.region T (2*r)) (cap 343 n * L) :=
  ⟨Subset.refl _, fun z _ => weight_bound hT hL p z⟩

theorem motion (hT : Cover.bounded T r) (hL : 0 ≤ L) (p : Heights T n) (c : ↥T) :
    Motion (cap 343 n) L c.val r (@Band.start n) (@Band.stop n)
      (Recovery.Block.Screen.region T (2*r) ∩ move c.val (box (2*r))) (Recovery.Block.Height.slope c.val r L)
      (fun u => clip (panel r L (Function.update p c u)) (move c.val (box (2*r)))) := by
  let t := Recovery.Block.Height.motion (le_refl T.card) hL r p c
  refine ⟨t.support,fun _ _ _ _ => weight_bound hT hL _ _,t.sign,t.fixed,?_,t.affine⟩
  intro i z hz
  obtain ⟨hi,_⟩ := middle hz
  refine ⟨(t.lower i z hz).1,?_⟩
  rw [Recovery.Block.Height.slope, ite_eq_left hi]
  exact div_le_self hL (cap_ge ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Screen
end
