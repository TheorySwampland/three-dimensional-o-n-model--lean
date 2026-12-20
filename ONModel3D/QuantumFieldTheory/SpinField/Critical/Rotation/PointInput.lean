module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Orbit

/-! Shared real point words and the quantitative time cutoff of
(2)–(3) in the ordered-time argument. Labels follow their points, including
the newly inserted midpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror coordinatePacketTransverse)
open scoped InnerProductSpace

variable {N : ℕ+} {M : MomentFamily N} {K : Kernel N} {i : Fin 3} {k : ℕ}

def Positive (i : Fin 3) (x : Config 2 k) : Prop :=
  (∀ j, 0 < x j i) ∧ Function.Injective (fun j => x j i)

def Spaced (i : Fin 3) (t : ℝ) (x : Config 2 k) : Prop :=
  (∀ j, t/2 ≤ x j i) ∧ ∀ a b, a ≠ b → t ≤ |x a i - x b i|

theorem Spaced.positive {x : Config 2 k} {t : ℝ} (hs : Spaced i t x) (ht : 0 < t) :
    Positive i x :=
  ⟨fun j => (half_pos ht).trans_le (hs.1 j), fun a b he => by
    by_contra h
    have := ht.trans_le (hs.2 a b h)
    simp [show x a i = x b i from he] at this⟩

def prepend (i : Fin 3) (t : ℝ) (x : Config 2 k) : Config 2 (k+1) :=
  Fin.cons ((t/2) • axis i) (fun a => x a + t • axis i)

@[simp] theorem prepend_zero (i : Fin 3) (t : ℝ) (x : Config 2 k) :
    prepend i t x 0 = (t/2) • axis i := by simp [prepend]

@[simp] theorem prepend_succ (i : Fin 3) (t : ℝ) (x : Config 2 k) (j : Fin k) :
    prepend i t x j.succ = x j + t • axis i := by simp [prepend]

/-- A common vector for each time-separated word. Its value outside
the positive chart is irrelevant. Ordering is imposed only by distinct times,
so that the left and right sides can use opposite index orders. -/
structure PointFamily (h : Reflected M (coordinateFieldMirror i)) (K : Kernel N) where
  vector : (k : ℕ) → (Fin k → Fin N) → Config 2 k → h.gram.Space
  gram : ∀ {k l : ℕ} (a : Fin k → Fin N) (b : Fin l → Fin N)
    {x : Config 2 k} {y : Config 2 l}, Positive i x → Positive i y →
    ⟪vector k a x,vector l b y⟫_ℂ =
      (K (k+l) (Fin.append a b)
        (Fin.append (fun j => (coordinateFieldMirror i).reflect (x j)) y) : ℂ)
  translate : ∀ {k : ℕ} (a : Fin k → Fin N) {x : Config 2 k}, Positive i x →
    ∀ t : ℝ, 0 ≤ t → ∀ y : Plane, orbit h t y (vector k a x) =
      vector k a (fun j => x j + (t • axis i + coordinatePacketTransverse i y))
  vacuum_norm : ‖vector 0 Fin.elim0 Fin.elim0‖ = 1

variable {h : Reflected M (coordinateFieldMirror i)}

def PointFamily.vacuum (V : PointFamily h K) : h.gram.Space := V.vector 0 Fin.elim0 Fin.elim0

theorem PointFamily.norm_vacuum (V : PointFamily h K) : ‖V.vacuum‖ = 1 := V.vacuum_norm

/-- The same operator is used across all lengths and words. The cutoff
threshold is logarithmic in the word length, independently of the spacing. -/
structure TimeCutoff (V : PointFamily h K) where
  C : ℝ
  c : ℝ
  q₀ : ℝ
  B : ℝ → ℝ
  one_le_C : 1 ≤ C
  c_pos : 0 < c
  q₀_pos : 0 < q₀
  B_eq : ∀ t, B t = C * (1 + t⁻¹^3)
  op : Fin N → ℝ → ℝ → h.gram.Space →L[ℂ] h.gram.Space
  norm_le : ∀ j t R, 0 < t → 0 ≤ R → ‖op j t R‖ ≤ R
  selfAdjoint : ∀ j t R, 0 < t → 0 ≤ R → IsSelfAdjoint (op j t R)
  tail : ∀ {k : ℕ} (l : Fin k → Fin N) (j : Fin N) {x : Config 2 k} {t R : ℝ},
    0 < t → Spaced i t x → 0 ≤ R → q₀ * Real.log (Real.exp 1 + k) ≤ R^2 / B t →
    ‖op j t R (V.vector k l x) - V.vector (k+1) (Fin.cons j l) (prepend i t x)‖ ≤
      Real.sqrt (B t) ^ (k+1) * Real.exp (-c * Real.exp (R^2 / (16*B t)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
