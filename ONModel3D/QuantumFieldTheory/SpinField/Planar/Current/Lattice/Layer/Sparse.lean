module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Shift

/-!
# Sparse layers of cubes

There are N layers at heights between t / 3 and 2 t / 3. The cubes of one
layer have half-size r = t / (30 N), and their centers form a square grid of
step 10 r. Each layer has 100 shifts of its grid by multiples of r. The mirror
images of all cubes in the plane 0 are added. A site at the height of a layer
lies in a cube for at least one shift of that layer.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open Finset QFTInfra.Foundation
open QFTModel.ONModel3D.StatisticalMechanics PhaseDiagram
open Critical (Spacing)
open Stress (position)
open Current.Lattice.Unique (flip)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {t : ℝ} {N M : ℕ}

/-- The half-size of a cube. -/
def cubeSize (t : ℝ) (N : ℕ) : ℝ := t / (30 * N)

/-- The height of a layer. -/
def height (t : ℝ) (N : ℕ) (j : Fin N) : ℝ := t / 3 + 10 * cubeSize t N * (j.val : ℝ)

/-- The side of the mirror, the layer and the position in the grid. -/
abbrev Label (N M : ℕ) : Type := Bool × Fin N × Fin (2 * M + 1) × Fin (2 * M + 1)

/-- One of 100 shifts in every layer. -/
abbrev Choice (N : ℕ) : Type := Fin N → Fin 10 × Fin 10

def center (t : ℝ) (s : Choice N) (i : Label N M) : Point 2 :=
  ![(if i.1 then -1 else 1) * height t N i.2.1,
    cubeSize t N * ((s i.2.1).1.val : ℝ) + 10 * cubeSize t N * ((i.2.2.1.val : ℝ) - M),
    cubeSize t N * ((s i.2.1).2.val : ℝ) + 10 * cubeSize t N * ((i.2.2.2.val : ℝ) - M)]

theorem cubeSize_pos (ht : 0 < t) (hN : 0 < N) : 0 < cubeSize t N := by
  have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  unfold cubeSize
  positivity

theorem cubeSize_mul (hN : 0 < N) : 30 * cubeSize t N * N = t := by
  have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  unfold cubeSize
  field_simp

theorem height_bounds (ht : 0 < t) (j : Fin N) :
    t / 3 ≤ height t N j ∧ height t N j + 10 * cubeSize t N ≤ 2 * t / 3 := by
  have hN : 0 < N := j.pos
  have hr := cubeSize_pos ht hN
  have hj : (j.val : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  have hm := mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 10 * cubeSize t N)
  have he := cubeSize_mul (t := t) hN
  unfold height
  exact ⟨le_add_of_nonneg_right (by positivity), by linarith only [hm, he]⟩

theorem center_near (ht : 0 < t) (s : Choice N) (i : Label N M) :
    |center t s i 0| + 5 * cubeSize t N ≤ t := by
  have h := height_bounds ht i.2.1
  have hr := cubeSize_pos ht i.2.1.pos
  have ha : |center t s i 0| = height t N i.2.1 := by
    change |(if i.1 then (-1 : ℝ) else 1) * height t N i.2.1| = _
    have hp : 0 < height t N i.2.1 := (by positivity : 0 < t / 3).trans_le h.1
    split <;> simp [abs_of_pos hp]
  rw [ha]
  linarith only [h.2, hr, ht]

theorem center_flip (s : Choice N) (i : Label N M) :
    center t s (!i.1, i.2) = flip 0 (center t s i) := by
  funext k
  fin_cases k
  · change (if !i.1 then (-1 : ℝ) else 1) * height t N i.2.1 =
      -((if i.1 then (-1 : ℝ) else 1) * height t N i.2.1)
    cases i.1 <;> simp
  · rfl
  · rfl

private theorem apart {x y : Point 2} (k : Fin 3) {d : ℝ} (h : d ≤ |x k - y k|) : d ≤ ‖x - y‖ :=
  h.trans ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (x - y) k))

private theorem step_apart {r : ℝ} (hr : 0 < r) {m n : ℕ} (h : m ≠ n) (u v : ℝ) (he : u = v) :
    10 * r ≤ |(u + 10 * r * (m : ℝ)) - (v + 10 * r * (n : ℝ))| := by
  have hi : (1 : ℝ) ≤ |(m : ℝ) - n| := by
    have hz : (1 : ℤ) ≤ |(m : ℤ) - n| := Int.one_le_abs (by omega)
    exact_mod_cast hz
  rw [he, show v + 10 * r * (m : ℝ) - (v + 10 * r * (n : ℝ)) = 10 * r * ((m : ℝ) - n) by ring,
    abs_mul, abs_of_pos (by positivity : 0 < 10 * r)]
  exact le_mul_of_one_le_right (by positivity) hi

/-- Different cubes are far apart on their own scale. -/
theorem center_apart (ht : 0 < t) (s : Choice N) {i k : Label N M} (h : i ≠ k) :
    10 * cubeSize t N ≤ ‖center t s i - center t s k‖ := by
  obtain ⟨b, j, p, q⟩ := i
  obtain ⟨b', j', p', q'⟩ := k
  have hr := cubeSize_pos ht j.pos
  have h₁ := height_bounds ht j
  have h₂ := height_bounds ht j'
  by_cases hb : b = b'
  · subst b'
    by_cases hj : j = j'
    · subst j'
      by_cases hp : p = p'
      · subst p'
        have hq : q.val ≠ q'.val := fun he => h (by rw [Fin.ext he])
        refine apart 2 ?_
        have hs := step_apart hr hq (cubeSize t N * ((s j).2.val : ℝ) - 10 * cubeSize t N * M) _ rfl
        refine hs.trans_eq (congrArg abs ?_)
        change _ = (cubeSize t N * ((s j).2.val : ℝ) + 10 * cubeSize t N * ((q.val : ℝ) - M)) -
          (cubeSize t N * ((s j).2.val : ℝ) + 10 * cubeSize t N * ((q'.val : ℝ) - M))
        ring
      · have hq : p.val ≠ p'.val := fun he => hp (Fin.ext he)
        refine apart 1 ?_
        have hs := step_apart hr hq (cubeSize t N * ((s j).1.val : ℝ) - 10 * cubeSize t N * M) _ rfl
        refine hs.trans_eq (congrArg abs ?_)
        change _ = (cubeSize t N * ((s j).1.val : ℝ) + 10 * cubeSize t N * ((p.val : ℝ) - M)) -
          (cubeSize t N * ((s j).1.val : ℝ) + 10 * cubeSize t N * ((p'.val : ℝ) - M))
        ring
    · have hq : j.val ≠ j'.val := fun he => hj (Fin.ext he)
      refine apart 0 ?_
      have hs := step_apart hr hq (t / 3) _ rfl
      change _ ≤ |(if b then (-1 : ℝ) else 1) * height t N j -
        (if b then (-1 : ℝ) else 1) * height t N j'|
      rw [← mul_sub, abs_mul]
      have ho : |(if b then (-1 : ℝ) else 1)| = 1 := by split <;> simp
      rw [ho, one_mul]
      exact hs
  · refine apart 0 ?_
    change _ ≤ |(if b then (-1 : ℝ) else 1) * height t N j -
      (if b' then (-1 : ℝ) else 1) * height t N j'|
    cases b <;> cases b' <;> simp only [reduceCtorEq, not_true_eq_false, ite_true, ite_false,
      Bool.false_eq_true] at hb ⊢
    · exact (by linarith only [h₁.1, h₁.2, h₂.1, ht] : _ ≤ _).trans (le_abs_self _)
    · exact (by linarith only [h₁.1, h₁.2, h₂.1, ht] : _ ≤ _).trans (neg_le_abs _)

private theorem digit {r y : ℝ} (hr : 0 < r) (hy : |y| ≤ 10 * r * M) :
    ∃ d : Fin 10, ∃ p : Fin (2 * M + 1),
      |y - (r * (d.val : ℝ) + 10 * r * ((p.val : ℝ) - M))| ≤ r := by
  have hb := abs_le.mp hy
  let u := ⌊y / r⌋
  have h₁ : (u : ℝ) * r ≤ y := (le_div_iff₀ hr).mp (Int.floor_le _)
  have h₂ : y < (u + 1) * r := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one _)
  have h₃ : -(10 * (M : ℤ)) ≤ u := Int.le_floor.mpr (by
    rw [le_div_iff₀ hr]
    push_cast
    linarith only [hb.1])
  have h₄ : u ≤ 10 * (M : ℤ) := by
    have hle : (u : ℝ) ≤ 10 * M := (Int.floor_le _).trans
      ((div_le_iff₀ hr).mpr (by linarith only [hb.2]))
    exact_mod_cast hle
  refine ⟨⟨(u % 10).toNat, by omega⟩, ⟨(u / 10 + M).toNat, by omega⟩, ?_⟩
  have e₁ : (((u % 10).toNat : ℕ) : ℝ) = ((u % 10 : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  have e₂ : (((u / 10 + M).toNat : ℕ) : ℝ) = ((u / 10 : ℤ) : ℝ) + M := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  have e₃ : ((u % 10 : ℤ) : ℝ) + 10 * ((u / 10 : ℤ) : ℝ) = u := by
    exact_mod_cast Int.emod_add_mul_ediv u 10
  dsimp only
  rw [e₁, e₂, show r * ((u % 10 : ℤ) : ℝ) + 10 * r * (((u / 10 : ℤ) : ℝ) + M - M) =
    (((u % 10 : ℤ) : ℝ) + 10 * ((u / 10 : ℤ) : ℝ)) * r by ring, e₃, abs_le]
  constructor <;> linarith only [h₁, h₂, hr]

/-- A point at the height of a layer lies in a cube for one of its shifts. -/
theorem center_hit (ht : 0 < t) (j : Fin N) {y : Point 2}
    (h₀ : |y 0 - height t N j| ≤ cubeSize t N) (h₁ : |y 1| ≤ 10 * cubeSize t N * M)
    (h₂ : |y 2| ≤ 10 * cubeSize t N * M) :
    ∃ c : Fin 10 × Fin 10, ∀ s : Choice N, s j = c →
      ∃ i : Label N M, ‖y - center t s i‖ ≤ cubeSize t N := by
  have hr := cubeSize_pos ht j.pos
  obtain ⟨d, p, hp⟩ := digit hr h₁
  obtain ⟨e, q, hq⟩ := digit hr h₂
  refine ⟨(d, e), fun s hs => ⟨(false, j, p, q), (pi_norm_le_iff_of_nonneg hr.le).mpr fun k => ?_⟩⟩
  rw [Real.norm_eq_abs]
  fin_cases k
  · change |y 0 - (if false = true then (-1 : ℝ) else 1) * height t N j| ≤ _
    simpa only [Bool.false_eq_true, ite_false, one_mul] using h₀
  · change |y 1 - (cubeSize t N * ((s j).1.val : ℝ) + 10 * cubeSize t N * ((p.val : ℝ) - M))| ≤ _
    rw [hs]
    exact hp
  · change |y 2 - (cubeSize t N * ((s j).2.val : ℝ) + 10 * cubeSize t N * ((q.val : ℝ) - M))| ≤ _
    rw [hs]
    exact hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
