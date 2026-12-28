module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sensor
import Mathlib.Tactic.Abel

/-! Compactly supported solenoidal tests on the cubic lattice.
Pairing with a two-coordinate circulation measures exactly one
component of the centered curl. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Difference

def step (i : Fin 3) : Site := Pi.single i 1

/-- Unnormalized centered difference. The mesh factor cancels when
a divergence is integrated along a lattice ray. -/
def delta (i : Fin 3) (f : Site → ℝ) (x : Site) : ℝ :=
  f (x + step i) - f (x - step i)

theorem commute (i j : Fin 3) (f : Site → ℝ) (x : Site) :
    delta i (delta j f) x = delta j (delta i f) x := by
  simp only [delta]
  rw [show x + step i + step j = x + step j + step i by abel,
    show x + step i - step j = x - step j + step i by abel,
    show x - step i + step j = x + step j - step i by abel,
    show x - step i - step j = x - step j - step i by abel]
  abel

def divergence (w : Fin 3 → Site → ℝ) (x : Site) : ℝ := ∑ i, delta i (w i) x

def spike (x y : Site) : ℝ := if y = x then 1 else 0

def loop (i j : Fin 3) (x : Site) (k : Fin 3) (y : Site) : ℝ :=
  (if k = i then delta j (spike x) y else 0) -
    (if k = j then delta i (spike x) y else 0)

theorem solenoidal (i j : Fin 3) (x y : Site) : divergence (loop i j x) y = 0 := by
  have he (k : Fin 3) : delta k (loop i j x k) y =
      (if k = i then delta i (delta j (spike x)) y else 0) -
        (if k = j then delta j (delta i (spike x)) y else 0) := by
    by_cases hi : k = i <;> by_cases hj : k = j <;>
      simp_all [delta, loop]
    abel
  simp only [divergence, he, Finset.sum_sub_distrib]
  simp [commute i j]

def frame (i j : Fin 3) (x : Site) : Finset Site :=
  {x - step i, x + step i, x - step j, x + step j}

theorem support (i j k : Fin 3) (x y : Site) (hy : y ∉ frame i j x) :
    loop i j x k y = 0 := by
  simp only [frame, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  simp [loop, delta, spike, ← eq_sub_iff_add_eq, sub_eq_iff_eq_add, hy]

def pair (B : Finset Site) (F w : Fin 3 → Site → ℝ) : ℝ :=
  ∑ y ∈ B, ∑ k, w k y * F k y

private theorem pairing {B : Finset Site} (f : Site → ℝ) {x : Site} {i : Fin 3}
    (h₁ : x - step i ∈ B) (h₂ : x + step i ∈ B) :
    ∑ y ∈ B, delta i (spike x) y * f y = -delta i f x := by
  simp [delta, spike, ← eq_sub_iff_add_eq, sub_eq_iff_eq_add, sub_mul,
    Finset.sum_sub_distrib, h₁, h₂]

theorem curl (F : Fin 3 → Site → ℝ) (i j : Fin 3) (x : Site) :
    pair (frame i j x) F (loop i j x) = delta i (F j) x - delta j (F i) x := by
  have hi := pairing (B := frame i j x) (F j) (i := i) (x := x)
    (by simp [frame]) (by simp [frame])
  have hj := pairing (B := frame i j x) (F i) (i := j) (x := x)
    (by simp [frame]) (by simp [frame])
  simp only [pair, loop, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hi, hj]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Difference
end
