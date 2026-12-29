module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Step

/-! The normal divergence is tested by four scalar entries of the
stress covariance. The expressions use only finitely many points,
all near the normal axis and away from the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

abbrev Profile := Fin 3 → Fin 3 → ℤ → ℤ → ℤ → ℝ

def stencil (f : Profile) (r z : ℤ) :=
  4 * (f 0 0 r 0 z - f 0 0 0 0 z) +
  2 * f 0 1 r r z +
  4 * (f 0 2 r 0 z - f 0 2 r 0 (z-r)) +
  (f 2 2 0 0 (z-r-r) - 2*f 2 2 0 0 (z-r) + f 2 2 0 0 z)

def side (x : ℤ) (i : Fin 3) := if i = 0 then x else 0

def lateral (x : ℤ) (i : Fin 3) := if i = 1 then x else 0

def normal (x : ℤ) (i : Fin 3) := if i = 2 then x else 0

def block (f : Profile) (r z : ℤ) (i k : Fin 3) :=
  (if k = 2 then 1 else -1) * (
    f i k (side r k - side r i) (lateral r k - lateral r i)
      (z - normal r k - normal r i) -
    f i k (side r k) (lateral r k) (z - normal r k) -
    f i k (-side r i) (-lateral r i) (z - normal r i) + f i k 0 0 z)

theorem reduce (f : Profile) (r z : ℤ)
    (hs : ∀ i k a b c, f i k a b c = f k i a b c)
    (hw : ∀ i k a b c, f i k a b c =
      f ((Equiv.swap 0 1) i) ((Equiv.swap 0 1) k) b a c)
    (hf : ∀ i k a b c, f i k (-a) b c =
      (if i = 0 then -1 else 1) * (if k = 0 then -1 else 1) * f i k a b c) :
    ∑ i, ∑ k, block f r z i k = stencil f r z := by
  have h₁ : ∀ a b c, f 1 0 a b c = f 0 1 b a c := by simpa using hw 1 0
  have h₂ : ∀ a b c, f 1 1 a b c = f 0 0 b a c := by simpa using hw 1 1
  have h₃ : ∀ a b c, f 1 2 a b c = f 0 2 b a c := by
    simpa [Equiv.swap_apply_def] using hw 1 2
  have h₄ : ∀ a b c, f 2 1 a b c = f 0 2 b a c :=
    fun a b c => (hs 2 1 a b c).trans (h₃ a b c)
  have h₅ : ∀ a b c, f 0 0 (-a) b c = f 0 0 a b c := by simpa using hf 0 0
  have h₆ : ∀ a b c, f 0 1 (-a) b c = -f 0 1 a b c := by simpa using hf 0 1
  have h₇ : ∀ a b c, f 0 2 (-a) b c = -f 0 2 a b c := by simpa using hf 0 2
  have h₈ (b c) : f 0 1 0 b c = 0 := by
    have h := h₆ 0 b c
    rw [neg_zero] at h
    linarith
  have h₉ (b c) : f 0 2 0 b c = 0 := by
    have h := h₇ 0 b c
    rw [neg_zero] at h
    linarith
  have h₀ (a c) : f 0 1 a 0 c = 0 :=
    (hs 0 1 a 0 c).trans ((h₁ a 0 c).trans (h₈ a c))
  norm_num [Fin.sum_univ_three,block,side,lateral,normal,stencil,h₁,h₂,h₃,h₄,
    hs 2 0,h₅,h₆,h₇,h₈,h₉,h₀]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
end
