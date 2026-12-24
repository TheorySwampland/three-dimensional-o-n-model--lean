module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Tiling
public import ONModel3D.StatisticalMechanics.Prism.Volume
public import ONModel3D.StatisticalMechanics.LayerBridge.Rim
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The free square section of an ordinary cube and its tiling of a periodic
square, center-plane/tilt-cost.md, lines 7–24 and 55–60. The two transverse
axes are placed in the last two coordinates of the prism -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter LeeYang PhaseDiagram
open PhaseDiagram.XY.Current (internalBonds mem_internal)
open LayerChain (face)
open scoped InnerProductSpace

variable {N : ℕ+} {k : Fin 3} {L : ℕ}


abbrev Plate (k : Fin 3) (L : ℕ) : Type := ↥(face k L)

abbrev Bond (k : Fin 3) (L : ℕ) : Type := ↥(internalBonds (face k L))

def left (e : Bond k L) : Plate k L := ⟨e.val.1, (mem_internal.mp e.property).1⟩

def right (e : Bond k L) : Plate k L := ⟨StatisticalMechanics.target e.val, (mem_internal.mp e.property).2⟩

theorem mem_face {x : Site} : x ∈ face k L ↔ (∀ d, -(L : ℤ) ≤ x d ∧ x d ≤ L) ∧ x k = 0 := by
  rw [face, Finset.mem_filter, PhaseDiagram.Pressure.box_mem_iff]

theorem weight_lateral (β : ℝ) (x : Pattern N (face k L)) :
    weight β (face k L) 0 x = Real.exp (β * lateral left right x) := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let τ : SpinConfiguration N := fun _ => s
  rw [← Prism.freeWeight_fill β (face k L) τ x, Prism.freeWeight_eq_sum, lateral]
  congr 2
  rw [← Finset.sum_coe_sort (internalBonds (face k L))
    fun e => ⟪(fillRegion (face k L) τ x e.1).val, (fillRegion (face k L) τ x (StatisticalMechanics.target e)).val⟫_ℝ]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨h1, h2⟩ := mem_internal.mp e.property
  simp only [fillRegion, dite_eq_left h1, dite_eq_left h2, left, right]

theorem bond_dir_ne (e : Bond k L) : e.val.2 ≠ k := by
  intro h
  obtain ⟨h1, h2⟩ := mem_internal.mp e.property
  have h3 := (mem_face.mp h1).2
  have h4 := (mem_face.mp h2).2
  simp only [StatisticalMechanics.target, Pi.add_apply, h3, h, Pi.single_eq_same] at h4
  omega

/-- The two transverse axes. -/
def axis (k : Fin 3) : Fin 2 → Fin 3 := ![if k = 0 then 1 else 0, if k = 2 then 1 else 2]

theorem axis_cases (k d : Fin 3) (h : d ≠ k) : d = axis k 0 ∨ d = axis k 1 := by
  revert k d
  decide

theorem axis_ne (k : Fin 3) (c : Fin 2) : axis k c ≠ k := by
  revert k c
  decide

theorem axis_injective (k : Fin 3) : axis k 0 ≠ axis k 1 := by
  revert k
  decide

variable {K M : ℕ}

/-- The number of a coordinate inside a row of blocks. -/
def place (L : ℕ) (c : Fin K) (z : ℤ) : ℕ := c * (2 * L + 1) + (z + L).toNat

theorem place_lt (hM : M = K * (2 * L + 1)) (c : Fin K) {z : ℤ} (h : -(L : ℤ) ≤ z ∧ z ≤ L) :
    place L c z < M := by
  have h1 : (z + L).toNat < 2 * L + 1 := by omega
  have h2 : (c : ℕ) + 1 ≤ K := c.isLt
  have h3 := Nat.mul_le_mul_right (2 * L + 1) h2
  rw [add_mul, one_mul] at h3
  unfold place
  omega

theorem place_inj {c d : Fin K} {z w : ℤ} (hz : -(L : ℤ) ≤ z ∧ z ≤ L) (hw : -(L : ℤ) ≤ w ∧ w ≤ L)
    (h : place L c z = place L d w) : c = d ∧ z = w := by
  have h1 : (z + L).toNat < 2 * L + 1 := by omega
  have h2 : (w + L).toNat < 2 * L + 1 := by omega
  have h3 := congrArg (· / (2 * L + 1)) h
  have h4 := congrArg (· % (2 * L + 1)) h
  simp only [place, Nat.mul_add_div (Nat.succ_pos (2 * L)), mul_comm _ (2 * L + 1),
    Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2] at h3 h4
  exact ⟨Fin.ext h3, by omega⟩

theorem cast_place_inj (hM : M = K * (2 * L + 1)) {c d : Fin K} {z w : ℤ}
    (hz : -(L : ℤ) ≤ z ∧ z ≤ L) (hw : -(L : ℤ) ≤ w ∧ w ≤ L)
    (h : (place L c z : ZMod M) = place L d w) : c = d ∧ z = w := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (place_lt hM c hz),
    Nat.mod_eq_of_lt (place_lt hM d hw)] at h
  exact place_inj hz hw h

theorem place_succ (c : Fin K) {z : ℤ} (hz : -(L : ℤ) ≤ z) :
    (place L c (z + 1) : ZMod M) = place L c z + 1 := by
  have h : place L c (z + 1) = place L c z + 1 := by
    unfold place
    omega
  rw [h, Nat.cast_succ]

def spot (k : Fin 3) (L K M : ℕ) (x : (Fin K × Fin K) × Plate k L) : ZMod M × ZMod M :=
  (place L x.1.1 (x.2.val (axis k 0)), place L x.1.2 (x.2.val (axis k 1)))

theorem spot_injective (hM : M = K * (2 * L + 1)) : Function.Injective (spot k L K M) := by
  rintro ⟨⟨c, d⟩, x⟩ ⟨⟨c', d'⟩, y⟩ h
  obtain ⟨hx, hx0⟩ := mem_face.mp x.property
  obtain ⟨hy, hy0⟩ := mem_face.mp y.property
  obtain ⟨h1, h2⟩ := cast_place_inj hM (hx _) (hy _) (congrArg Prod.fst h)
  obtain ⟨h3, h4⟩ := cast_place_inj hM (hx _) (hy _) (congrArg Prod.snd h)
  have he : x = y := by
    refine Subtype.ext (funext fun e => ?_)
    by_cases hk : e = k
    · rw [hk, hx0, hy0]
    rcases axis_cases k e hk with rfl | rfl
    · exact h2
    · exact h4
  rw [show c = c' from h1, show d = d' from h3, he]

variable [NeZero M]

theorem spot_bijective (hM : M = K * (2 * L + 1)) : Function.Bijective (spot k L K M) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨spot_injective hM, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, LayerBridge.face_card, ZMod.card]
  rw [hM]
  ring

/-- The periodic square consists of disjoint copies of the free section. -/
def tiling (k : Fin 3) (hM : M = K * (2 * L + 1)) :
    Tiling (left (k := k) (L := L)) right (Fin K × Fin K) M where
  site := Equiv.ofBijective _ (spot_bijective hM)
  dir e := if e.val.2 = axis k 0 then 1 else 2
  dir_ne e := by split <;> decide
  next c e := by
    have hx := (mem_face.mp (mem_internal.mp e.property).1).1
    change spot k L K M (c, right e) = spot k L K M (c, left e) + shift M _
    rcases axis_cases k e.val.2 (bond_dir_ne e) with h | h
    · rw [ite_eq_left h]
      refine Prod.ext ?_ ?_
      · change (place L c.1 ((e.val.1 + Pi.single e.val.2 1 : Site) (axis k 0)) : ZMod M) =
          place L c.1 (e.val.1 (axis k 0)) + (((Pi.single 1 1 : Site) 1 : ℤ) : ZMod M)
        rw [Pi.add_apply, h, Pi.single_eq_same, place_succ c.1 (hx _).1, Pi.single_eq_same,
          Int.cast_one]
      · change (place L c.2 ((e.val.1 + Pi.single e.val.2 1 : Site) (axis k 1)) : ZMod M) =
          place L c.2 (e.val.1 (axis k 1)) + (((Pi.single 1 1 : Site) 2 : ℤ) : ZMod M)
        rw [Pi.add_apply, h, Pi.single_eq_of_ne (axis_injective k).symm, add_zero,
          Pi.single_eq_of_ne (by decide), Int.cast_zero, add_zero]
    · have h0 : e.val.2 ≠ axis k 0 := h.trans_ne (axis_injective k).symm
      rw [ite_eq_right h0]
      refine Prod.ext ?_ ?_
      · change (place L c.1 ((e.val.1 + Pi.single e.val.2 1 : Site) (axis k 0)) : ZMod M) =
          place L c.1 (e.val.1 (axis k 0)) + (((Pi.single 2 1 : Site) 1 : ℤ) : ZMod M)
        rw [Pi.add_apply, h, Pi.single_eq_of_ne (axis_injective k), add_zero,
          Pi.single_eq_of_ne (by decide), Int.cast_zero, add_zero]
      · change (place L c.2 ((e.val.1 + Pi.single e.val.2 1 : Site) (axis k 1)) : ZMod M) =
          place L c.2 (e.val.1 (axis k 1)) + (((Pi.single 2 1 : Site) 2 : ℤ) : ZMod M)
        rw [Pi.add_apply, h, Pi.single_eq_same, place_succ c.2 (hx _).1, Pi.single_eq_same,
          Int.cast_one]
  inj := by
    intro e f h
    have h1 : e.val.1 = f.val.1 := congrArg (fun z => z.1.val) h
    have h2 : (if e.val.2 = axis k 0 then (1 : Fin 3) else 2) =
        if f.val.2 = axis k 0 then 1 else 2 := congrArg Prod.snd h
    refine Subtype.ext (Prod.ext h1 ?_)
    rcases axis_cases k e.val.2 (bond_dir_ne e) with h3 | h3 <;>
      rcases axis_cases k f.val.2 (bond_dir_ne f) with h4 | h4 <;>
        simp [h3, h4, (axis_injective k).symm] at h2 ⊢

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
