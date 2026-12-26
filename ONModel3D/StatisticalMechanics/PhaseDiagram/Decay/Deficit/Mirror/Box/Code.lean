module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box.Gap

/-! A code fixes the box of the first end and either the exact fine offset or a neighboring coarse box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box

open Finset

variable {f n : ℕ} {D : Finset (Tag f n)}

variable {p : ℤ} {W : ℕ} {w : Fin n → ℕ} {z z' u : Tag f n → Mark}

/-- The normal index counts from the mirror. -/
def index (p : ℤ) (W : ℕ) (x : Site) : Site :=
  fun c => (x c - axis p c) / W

def origin (p : ℤ) (W : ℕ) (v : Site) : Site := fun c => axis p c + W * v c

theorem index_dist (p : ℤ) (hW : 1 ≤ W) (x : Site) (c : Fin 3) :
    |x c - origin p W (index p W x) c| < (W : ℤ) := by
  have h := (grid_interval (u := x c) (a := axis p c) hW).2 rfl
  rw [abs_lt, origin, index]
  omega

def pack (p : ℤ) (W : ℕ) (a : Tag f n) (m : Mark) : Mark :=
  (index p W m.1, a.elim (fun _ => m.2.1 - m.1)
    (fun _ => index p W m.2.1 - index p W m.1), m.2.2)

def unpack (p : ℤ) (W : ℕ) (a : Tag f n) (u : Mark) : Mark :=
  (origin p W u.1, a.elim (fun _ => u.2.1 + origin p W u.1)
    (fun _ => origin p W (u.2.1 + u.1)), u.2.2)

/-- The code is padded off the active labels in the same way as the marks. -/
def code (p : ℤ) (W : ℕ) (D : Finset (Tag f n)) (z : Tag f n → Mark) : Tag f n → Mark :=
  paste D (fun a => pack p W a (z a)) 0

theorem packed (hu : code p W D z = u) {a : Tag f n} (ha : a ∈ D) :
    pack p W a (z a) = u a := by
  rw [← hu, code, paste, ite_eq_left ha]

theorem same_shift {U : Tag f n → Finset Mark} (hz : z ∈ sample U D)
    (hu : code p W D z = u) (a : Tag f n) : (z a).2.2 = (u a).2.2 := by
  by_cases ha : a ∈ D
  · rw [← packed hu ha]
    rfl
  · rw [← hu, code, paste, ite_eq_right ha, (mem_sample.1 hz).2 _ ha]
    rfl

theorem same_front {U : Tag f n → Finset Mark} (hz : z ∈ sample U D)
    (hu : code p W D z = u) : front z = front u := by
  ext ⟨e,t⟩
  rw [mem_front, mem_front, same_shift hz hu]

theorem same_offset (hu : code p W D z = u) (hv : code p W D z' = u)
    {e : Fin f} (he : .inl e ∈ D) :
    (z (.inl e)).2.1 - (z (.inl e)).1 = (z' (.inl e)).2.1 - (z' (.inl e)).1 :=
  congrArg (fun m : Mark => m.2.1) ((packed hu he).trans (packed hv he).symm)

private theorem reflect_dist (p : ℤ) (x y : Site) (c : Fin 3) :
    |reflect p x c - reflect p y c| = |x c - y c| := by
  fin_cases c <;> simp [reflect]
  exact abs_sub_comm _ _

private theorem slide_dist (t : ℤ) (x y : Site) (c : Fin 3) :
    |slide t x c - slide t y c| = |x c - y c| := by
  rw [slide_eq, slide_eq, Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]

theorem place_box (hW : 1 ≤ W) (hu : code p W D z = u) (w : Fin n → ℕ)
    (a : Endpoint f n) (ha : a ∈ ends D) (c : Fin 3) :
    |(place p w z a c:ℝ) - place p w (fun l => unpack p W l (u l)) a c| ≤ W := by
  suffices |place p w z a c - place p w (fun l => unpack p W l (u l)) a c| ≤ (W:ℤ) by
    exact_mod_cast this
  have hh := packed hu (mem_over.1 ha)
  rcases a with ⟨e | e, t⟩ <;> cases t <;>
    simp only [place, ← hh, unpack, pack, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true,
      ite_false, ite_true, slide_dist, reflect_dist, sub_add_cancel]
  · rw [Pi.add_apply, Pi.sub_apply]
    have h := index_dist p hW (z (.inl e)).1 c
    rw [abs_le]
    rw [abs_lt] at h
    omega
  all_goals exact (index_dist _ hW _ _).le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box
end
