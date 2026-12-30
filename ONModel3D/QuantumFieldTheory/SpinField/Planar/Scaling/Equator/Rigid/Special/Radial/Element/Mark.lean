module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Word
import Mathlib.Tactic.Linarith

/-! The limiting positions of the two words. On their test supports, the
marks are distinct and are disjoint from the translated central table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical Metric Set QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom renaming timeReflection → reverseTime

variable {m n : ℕ} {f : Fin m → RealTest} {q : Fin n → RealTest} {a b δ : ℝ}

structure Admissible (f : Fin n → RealTest) : Prop where
  compact : ∀ i, HasCompactSupport ⇑(f i)
  future : ∀ i x, x ∈ tsupport ⇑(f i) → 0 < x 0
  separate : FirstZero.Ball.Separate f

def boxOf (f : Fin n → RealTest) : Set (Config 2 n) :=
  univ.pi fun i => tsupport ⇑(f i)

theorem compact_boxOf (hc : ∀ i, HasCompactSupport ⇑(f i)) : IsCompact (boxOf f) :=
  isCompact_univ_pi hc

theorem compact_append (hf : Admissible f) (hq : Admissible q) :
    ∀ i, HasCompactSupport ⇑(Fin.append f q i) := by
  intro i
  cases i using Fin.addCases with
  | left j => simpa only [Fin.append_left] using hf.compact j
  | right j => simpa only [Fin.append_right] using hq.compact j

theorem Admissible.injective (h : Admissible f) {x : Config 2 m} (hx : x ∈ boxOf f) :
    Function.Injective x := by
  intro i j hij
  by_contra hne
  exact Set.disjoint_left.mp (h.separate hne) (hx i (mem_univ _)) (hij.symm ▸ hx j (mem_univ _))

def planePoint (z : ℂ) : Point 2 := ![0,z.re,z.im]

def clockPoint (a : ℝ) : Point 2 := a • QFTInfra.CFT.axis 0

theorem clockPoint_zero (a : ℝ) : clockPoint a 0 = a := by simp [clockPoint, QFTInfra.CFT.axis]

def marks (m n : ℕ) (z : ℂ) (a b : ℝ) (x : Config 2 (m+n)) : Config 2 (m+n) :=
  Fin.append (fun j => reverseTime 2 (planePoint (-z) + x (Fin.castAdd n j)))
    (fun j => clockPoint a + clockPoint b + (planePoint (-z) + x (Fin.natAdd m j)))

theorem reverse_injective : Function.Injective (reverseTime 2) := by
  have h : Function.Involutive (reverseTime 2) := by
    intro x
    funext j
    by_cases hj : j = 0 <;> simp [reverseTime, hj]
  exact h.injective

theorem marks_safe (hf : Admissible f) (hq : Admissible q)
    {x : Config 2 (m+n)} (hx : x ∈ boxOf (Fin.append f q)) (z : ℂ)
    (hδ : 0 ≤ δ) (ha : 16*δ < a) (hb : 16*δ < b) :
    Function.Injective (marks m n z a b x) ∧
      ∀ j, marks m n z a b x j ∉ (fun u => u + clockPoint a) '' ball 0 δ := by
  have hl : (fun j => x (Fin.castAdd n j)) ∈ boxOf f := by
    intro j _
    simpa only [Fin.append_left] using hx (Fin.castAdd n j) (mem_univ _)
  have hr : (fun j => x (Fin.natAdd m j)) ∈ boxOf q := by
    intro j _
    simpa only [Fin.append_right] using hx (Fin.natAdd m j) (mem_univ _)
  have h₁ (j : Fin m) : 0 < x (Fin.castAdd n j) 0 := hf.future j _ (hl j (mem_univ _))
  have h₂ (j : Fin n) : 0 < x (Fin.natAdd m j) 0 := hq.future j _ (hr j (mem_univ _))
  have hp : planePoint (-z) 0 = 0 := rfl
  constructor
  · refine Fin.append_injective_iff.mpr ⟨fun i j he => hf.injective hl (add_left_cancel (reverse_injective he)),
      fun i j he => hq.injective hr (add_left_cancel (add_left_cancel he)), ?_⟩
    intro i j he
    have he' := congrFun he 0
    simp only [reverseTime, ite_true, Pi.add_apply, clockPoint_zero, hp, zero_add] at he'
    linarith [h₁ i, h₂ j]
  · intro i
    rintro ⟨u, hu, he⟩
    have hl' := abs_lt.mp ((norm_le_pi_norm u 0).trans_lt (mem_ball_zero_iff.mp hu))
    have he' := congrFun he 0
    cases i using Fin.addCases with
    | left j =>
      simp only [marks, Fin.append_left, reverseTime, ite_true, Pi.add_apply, clockPoint_zero, hp, zero_add] at he'
      linarith [h₁ j]
    | right j =>
      simp only [marks, Fin.append_right, Pi.add_apply, clockPoint_zero, hp, zero_add] at he'
      linarith [h₂ j]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
end
