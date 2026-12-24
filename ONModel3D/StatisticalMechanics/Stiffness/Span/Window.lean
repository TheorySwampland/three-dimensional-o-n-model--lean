module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Shape
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The weight of a site and the conductance of its rays are combinations of
the heights in a fixed window around the site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open Directional (adjacent mem_adjacent)
open Stiffness.Geometry (bondsIn mem_bondsIn)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {β : ℝ} {x y : Site → ℝ} {i u v z : Site} {n l r k : ℕ} {d : Fin 3 × Bool}

theorem mem_window : z ∈ move i (box r) ↔ ∀ j, |z j - i j| ≤ r := by
  have h : z = i + (z - i) := by abel
  rw [h, mem_move, Pressure.box_mem_iff]
  refine forall_congr' fun j => ?_
  rw [abs_le]
  simp

theorem window_mono (h : l ≤ r) : move i (box l) ⊆ move i (box r) := fun _ hz =>
  mem_window.mpr fun j => (mem_window.mp hz j).trans (by exact_mod_cast h)

theorem self_mem_window : i ∈ move i (box r) := mem_window.mpr fun j => by simp

/-- The sign of a direction. -/
def way (b : Bool) : ℤ := if b then 1 else -1

theorem abs_way (b : Bool) : |way b| = 1 := by cases b <;> rfl

theorem step_apply (d : Fin 3 × Bool) (j : Fin 3) : step d j = if j = d.1 then way d.2 else 0 := by
  rcases d with ⟨m, b⟩
  by_cases h : j = m
  · subst h
    cases b <;> simp [step, way]
  · cases b <;> simp [step, h]

/-- The coordinates of a ray. -/
theorem along_apply (u : Site) (k : ℕ) (d : Fin 3 × Bool) (j : Fin 3) :
    (u + k • step d) j = u j + if j = d.1 then k * way d.2 else 0 := by
  rw [Pi.add_apply, Pi.smul_apply, step_apply]
  split_ifs <;> simp

theorem along_mem (hu : u ∈ move i (box l)) (h : l + k ≤ r) (d : Fin 3 × Bool) :
    u + k • step d ∈ move i (box r) := by
  refine mem_window.mpr fun j => ?_
  have h1 := mem_window.mp hu j
  have h2 : |(if j = d.1 then (k:ℤ) * way d.2 else 0)| ≤ k := by
    split_ifs
    · rw [abs_mul, abs_way, mul_one, abs_of_nonneg (Int.natCast_nonneg k)]
    · simp
  rw [along_apply]
  calc _ = |(u j - i j) + if j = d.1 then (k:ℤ) * way d.2 else 0| := by congr 1; ring
    _ ≤ l + k := (abs_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ r := by exact_mod_cast h

theorem adjacent_eq_step (h : v ∈ adjacent u) : ∃ d, v = u + step d := by
  obtain ⟨j, rfl | rfl⟩ := mem_adjacent.mp h
  · exact ⟨(j, true), rfl⟩
  · exact ⟨(j, false), sub_eq_add_neg _ _⟩

theorem step_adjacent (u : Site) (d : Fin 3 × Bool) : u + step d ∈ adjacent u := by
  rcases d with ⟨j, b⟩
  cases b
  · exact mem_adjacent.mpr ⟨j, .inr (sub_eq_add_neg _ _).symm⟩
  · exact mem_adjacent.mpr ⟨j, .inl rfl⟩

theorem adjacent_mem (h : v ∈ adjacent u) (hu : u ∈ move i (box l)) (hr : l + 1 ≤ r) :
    v ∈ move i (box r) := by
  obtain ⟨d, rfl⟩ := adjacent_eq_step h
  simpa using along_mem hu hr d

theorem mem_sphere : z ∈ sphere i l ↔ (∀ j, |z j - i j| ≤ l) ∧ ∃ j, |z j - i j| = l := by
  rw [sphere, Finset.mem_filter, mem_window]

theorem sphere_bonds (hl : 1 ≤ l) (i : Site) : (bondsIn (sphere i l)).Nonempty := by
  have h0 : (0 : Fin 3) ≠ 1 := by decide
  have hl' : (1:ℤ) ≤ l := by exact_mod_cast hl
  refine ⟨(i + Pi.single 0 (l:ℤ), 1), mem_bondsIn.mpr ⟨mem_sphere.mpr ⟨fun j => ?_, 0, by simp⟩,
    mem_sphere.mpr ⟨fun j => ?_, 0, by simp [target, h0]⟩⟩⟩
  · by_cases h : j = 0
    · subst h
      simp
    · simp [h]
  · by_cases h : j = 0
    · subst h
      simp [target, h0]
    · by_cases h' : j = 1
      · subst h'
        simpa [target] using hl'
      · simp [target, h, h']

theorem margin_eq : margin = 4 := by unfold margin; rfl

theorem mem_near {e : LatticeBond} :
    e ∈ near i ↔ e.1 ∈ move i (box margin) ∧ target e ∈ move i (box margin) := mem_bondsIn

/-- The bonds near a site in coordinates. -/
theorem mem_near_iff {e : LatticeBond} :
    e ∈ near i ↔ (∀ j, |e.1 j - i j| ≤ 4) ∧ ∀ j, |target e j - i j| ≤ 4 := by
  rw [mem_near, mem_window, mem_window, margin_eq]
  rfl

theorem box_bonds (hr : 1 ≤ r) (i : Site) : (bondsIn (move i (box r))).Nonempty := by
  refine ⟨(i, 0), mem_bondsIn.mpr ⟨self_mem_window, ?_⟩⟩
  have h : target (i, 0) ∈ adjacent i := step_adjacent i (0, true)
  exact adjacent_mem h (self_mem_window (r := 0)) (by omega)

theorem ray_shape (hn : 1 ≤ n) (hu : u ∈ move i (box l)) (hr : l + n ≤ r) (d : Fin 3 × Bool) :
    Shape β (move i (box r) : Set Site) false fun x y => ray β x y n u d :=
  .sum (Finset.nonempty_range_iff.mpr (by omega)) fun k hk => by
    have := Finset.mem_range.mp hk
    exact .inv (.wire (along_mem hu (by omega) d) (along_mem hu (by omega) d))

theorem fan_shape (hn : 1 ≤ n) (hu : u ∈ move i (box l)) (hr : l + n ≤ r) :
    Shape β (move i (box r) : Set Site) true fun x y => fan β x y n u :=
  .sum Finset.univ_nonempty fun d _ => .inv (ray_shape hn hu hr d)

theorem fans_shape (hn : 1 ≤ n) (hr : 4 + n ≤ r) :
    Shape β (move i (box r) : Set Site) false fun x y =>
      ∑ e ∈ near i, (fan β x y n e.1 + fan β x y n (target e))⁻¹ := by
  have h4 := margin_eq
  refine .sum (box_bonds (by omega) i) fun e he => ?_
  obtain ⟨h1, h2⟩ := mem_near.mp he
  exact .inv (.add (fan_shape hn h1 (by omega)) (fan_shape hn h2 (by omega)))

theorem hub_shape (hn : 1 ≤ n) (hr : 2 * n ≤ r) :
    Shape β (move i (box r) : Set Site) true fun x y => hub β x y n i := by
  refine .sum ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun l hl => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hl
  have hs {z : Site} (hz : z ∈ sphere i l) : z ∈ move i (box r) :=
    window_mono (h2.trans hr) (Finset.mem_filter.mp hz).1
  refine .inv (b := false) (.sum (sphere_bonds (hn.trans h1) i) fun e he => ?_)
  obtain ⟨h3, h4⟩ := mem_bondsIn.mp he
  exact .inv (.wire (hs h3) (hs h4))

/-- The part of the weight beyond one. -/
def surplus (β : ℝ) (n : ℕ) (i : Site) (x y : Site → ℝ) : ℝ :=
  (hub β x y n i)⁻¹ +
    ∑ e ∈ near i, (fan β x y (3 * n) e.1 + fan β x y (3 * n) (target e))⁻¹ +
      ((∑ z ∈ adjacent i, x z)⁻¹ + (∑ z ∈ adjacent i, y z)⁻¹)

theorem weight_eq (β : ℝ) (x y : Site → ℝ) (n : ℕ) (i : Site) :
    weight β x y n i = 1 + surplus β n i x y := by
  rw [weight, surplus]
  ring

theorem surplus_shape (hn : 1 ≤ n) (i : Site) :
    Shape β (move i (box (reach n)) : Set Site) false (surplus β n i) := by
  have ha : (adjacent i).Nonempty := ⟨_, step_adjacent i (0, true)⟩
  have hr : reach n = 3 * n + 5 := rfl
  generalize reach n = r at hr ⊢
  have hw (z : Site) (hz : z ∈ adjacent i) : z ∈ (move i (box r) : Set Site) :=
    Finset.mem_coe.mpr (adjacent_mem hz (self_mem_window (r := 0)) (by omega))
  have h1 : Shape β (move i (box r) : Set Site) true fun x _ => ∑ z ∈ adjacent i, x z :=
    .sum ha fun z hz => .first (hw z hz)
  have h2 : Shape β (move i (box r) : Set Site) true fun _ y => ∑ z ∈ adjacent i, y z :=
    .sum ha fun z hz => .second (hw z hz)
  exact .add (.add (.inv (hub_shape hn (by omega)))
    (fans_shape (by omega) (by omega))) (.add (.inv h1) (.inv h2))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
