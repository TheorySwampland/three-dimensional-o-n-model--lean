module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Definition
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Cubes whose interiors are separated by a frame of thickness two, and the
edges which read an interior angle, uniform-phase-diagram/center/angle.md,
lines 32–45. The kernel of the quotient map is divisible by the side length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

def unit (k : Fin 3) : Site := Pi.single k 1

def cube (m : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Ico 0 (m : ℤ)

def interior (m : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Ico 1 ((m : ℤ) - 1)

/-- The inner cube at distance `d` from the faces. -/
def core (m d : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Ico (d : ℤ) ((m : ℤ) - d)

/-- The edges of a cube with an endpoint in the interior. -/
def touch (m : ℕ) : Finset (Site × Fin 3) :=
  (cube m ×ˢ Finset.univ).filter fun e => e.1 ∈ interior m ∨ e.1 + unit e.2 ∈ interior m

variable {m : ℕ} {x : Site}

theorem mem_cube : x ∈ cube m ↔ ∀ k, 0 ≤ x k ∧ x k < m := by simp [cube]

theorem mem_interior : x ∈ interior m ↔ ∀ k, 1 ≤ x k ∧ x k < m - 1 := by simp [interior]

theorem mem_core {d : ℕ} : x ∈ core m d ↔ ∀ k, (d : ℤ) ≤ x k ∧ x k < m - d := by simp [core]

theorem unit_apply (k l : Fin 3) : unit k l = if l = k then 1 else 0 := by
  simp [unit, Pi.single_apply]

theorem interior_subset : interior m ⊆ cube m := fun x hx => by
  rw [mem_interior] at hx
  rw [mem_cube]
  exact fun k => ⟨by linarith [(hx k).1], by linarith [(hx k).2]⟩

theorem cube_of_add_interior {k : Fin 3} (hx : x + unit k ∈ interior m) : x ∈ cube m := by
  rw [mem_interior] at hx
  rw [mem_cube]
  intro l
  have h := hx l
  rw [Pi.add_apply, unit_apply] at h
  split_ifs at h <;> constructor <;> linarith [h.1, h.2]

theorem add_cube_of_interior {k : Fin 3} (hx : x ∈ interior m) : x + unit k ∈ cube m := by
  rw [mem_interior] at hx
  rw [mem_cube]
  intro l
  have h := hx l
  rw [Pi.add_apply, unit_apply]
  split_ifs <;> constructor <;> linarith [h.1, h.2]

theorem mem_touch {e : Site × Fin 3} :
    e ∈ touch m ↔ e.1 ∈ interior m ∨ e.1 + unit e.2 ∈ interior m := by
  rw [touch, Finset.mem_filter, Finset.mem_product]
  refine ⟨fun h => h.2, fun h => ⟨⟨?_, Finset.mem_univ _⟩, h⟩⟩
  exact h.elim (fun h => interior_subset h) cube_of_add_interior

theorem left_mem (e : ↥(touch m)) : e.val.1 ∈ cube m :=
  (Finset.mem_product.mp (Finset.mem_filter.mp e.property).1).1

theorem right_mem (e : ↥(touch m)) : e.val.1 + unit e.val.2 ∈ cube m :=
  (mem_touch.mp e.property).elim add_cube_of_interior fun h => interior_subset h

def left (m : ℕ) (e : ↥(touch m)) : ↥(cube m) := ⟨e.val.1, left_mem e⟩

def right (m : ℕ) (e : ↥(touch m)) : ↥(cube m) := ⟨e.val.1 + unit e.val.2, right_mem e⟩

def site (m : ℕ) (y : ↥(interior m)) : ↥(cube m) := ⟨y.val, interior_subset y.property⟩

theorem site_injective (m : ℕ) : Function.Injective (site m) := fun _ _ h =>
  Subtype.ext (congrArg (fun z : ↥(cube m) => z.val) h)

theorem card_cube (m : ℕ) : (cube m).card = m^3 := by
  simp [cube, Fintype.card_piFinset]

theorem card_interior (m : ℕ) : (interior m).card = (m - 2)^3 := by
  have h : ((m : ℤ) - 1 - 1).toNat = m - 2 := by omega
  simp [interior, Fintype.card_piFinset, h]

theorem card_touch_le (m : ℕ) : (touch m).card ≤ 3 * m^3 := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, card_cube, Finset.card_univ, Fintype.card_fin, mul_comm]

theorem card_touch_ge (m : ℕ) : 3 * (m - 2)^3 ≤ (touch m).card := by
  rw [← card_interior, mul_comm]
  have h := Finset.card_le_card (s := interior m ×ˢ (Finset.univ : Finset (Fin 3))) (t := touch m)
    fun e he => mem_touch.mpr (Or.inl (Finset.mem_product.mp he).1)
  rwa [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h

section Quotient

variable {T : Type} [AddCommGroup T] {p : Site →+ T}

/-- The residue classes of the coordinates of a lift. -/
def residue (p : Site →+ T) (m : ℕ) (t : T) (k : Fin 3) : ZMod m :=
  ((Function.invFun (fun x => p x) t k : ℤ) : ZMod m)

variable (hp : Function.Surjective p) (hm : ∀ x, p x = 0 → ∀ k, (m : ℤ) ∣ x k)
include hp hm

theorem residue_map (x : Site) (k : Fin 3) : residue p m (p x) k = ((x k : ℤ) : ZMod m) := by
  have h : p (Function.invFun (fun x => p x) (p x)) = p x := Function.rightInverse_invFun hp (p x)
  have hd := hm (Function.invFun (fun x => p x) (p x) - x) (by rw [map_sub, h, sub_self]) k
  rw [residue, ← sub_eq_zero, ← Int.cast_sub]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd

theorem residue_add (t : T) (y : Site) (k : Fin 3) :
    residue p m (t + p y) k = residue p m t k + ((y k : ℤ) : ZMod m) := by
  obtain ⟨x, rfl⟩ := hp t
  rw [← map_add, residue_map hp hm, residue_map hp hm, Pi.add_apply, Int.cast_add]

/-- A point of the quotient has a unique position in the cubes with a given offset. -/
theorem position_unique {t s : T} (hr : residue p m t = residue p m s) {x y : Site}
    (hx : x ∈ cube m) (hy : y ∈ cube m) (he : t + p x = s + p y) : x = y ∧ t = s := by
  have h : x = y := by
    funext k
    have h1 := congrFun (congrArg (residue p m) he) k
    rw [residue_add hp hm, residue_add hp hm, hr, add_right_inj] at h1
    have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
    have h3 := mem_cube.mp hx k
    have h4 := mem_cube.mp hy k
    obtain ⟨c, hc⟩ := h2
    have hc0 : c = 0 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h5 | h5
      · nlinarith
      · nlinarith
    rw [hc0, mul_zero] at hc
    linarith
  exact ⟨h, by rwa [h, add_left_inj] at he⟩

theorem exists_position (hm0 : 0 < m) (o : Fin 3 → ZMod m) (t : T) :
    ∃ x ∈ cube m, residue p m (t - p x) = o := by
  have : NeZero m := ⟨hm0.ne'⟩
  let x : Site := fun k => ((residue p m t k - o k).val : ℤ)
  refine ⟨x, mem_cube.mpr fun k => ⟨Int.natCast_nonneg _, ?_⟩, funext fun k => ?_⟩
  · have h : ((residue p m t k - o k).val : ℤ) < m := by exact_mod_cast ZMod.val_lt _
    exact h
  · have h := residue_add hp hm (t - p x) x k
    rw [sub_add_cancel] at h
    have hx : ((x k : ℤ) : ZMod m) = residue p m t k - o k := by
      simp [x]
    rw [hx] at h
    linear_combination -h

/-- The cubes with a given offset fill the quotient. -/
def tile (hm0 : 0 < m) (o : Fin 3 → ZMod m) :
    {t : T // residue p m t = o} × ↥(cube m) ≃ T :=
  Equiv.ofBijective (fun q => q.1.val + p q.2.val) ⟨fun a b h => by
      obtain ⟨h1, h2⟩ := position_unique hp hm (a.1.property.trans b.1.property.symm)
        a.2.property b.2.property h
      exact Prod.ext (Subtype.ext h2) (Subtype.ext h1), fun t => by
      obtain ⟨x, hx, ho⟩ := exists_position hp hm hm0 o t
      exact ⟨(⟨t - p x, ho⟩, ⟨x, hx⟩), sub_add_cancel _ _⟩⟩

end Quotient

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
