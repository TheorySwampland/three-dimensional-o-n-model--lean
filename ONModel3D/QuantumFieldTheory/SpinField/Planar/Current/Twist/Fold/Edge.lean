module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Fold.Pin

/-! Decompose a bond after pinning. A bond between two fixed spins
becomes a constant. A bond with one fixed spin becomes a site field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Fold

open StatisticalMechanics PhaseDiagram XY
open FixedCenter.Large.Plane (shifted)
open NonGaussian.Bridge (Graph)

variable {V E : Type} (G : NonGaussian.Bridge.Graph V E) (s : V → Option Bool)

def active (e : E) : ℝ :=
  if s (G.left e) ≠ none ∧ s (G.right e) ≠ none then G.coupling e else 0

def fromLeft (e : E) : ℝ :=
  if s (G.left e) ≠ none ∧ s (G.right e) = none then G.coupling e else 0

def fromRight (e : E) : ℝ :=
  if s (G.left e) = none ∧ s (G.right e) ≠ none then G.coupling e else 0

def constant (e : E) : ℝ :=
  if s (G.left e) = none ∧ s (G.right e) = none then G.coupling e else 0

theorem active_bounds (e : E) : 0 ≤ active G s e ∧ active G s e ≤ G.coupling e :=
  ⟨ite_nonneg (G.nonneg e) le_rfl,by unfold active; split; exacts [le_rfl,G.nonneg e]⟩

theorem left_bounds (e : E) : 0 ≤ fromLeft G s e ∧ fromLeft G s e ≤ G.coupling e :=
  ⟨ite_nonneg (G.nonneg e) le_rfl,by unfold fromLeft; split; exacts [le_rfl,G.nonneg e]⟩

theorem right_bounds (e : E) : 0 ≤ fromRight G s e ∧ fromRight G s e ≤ G.coupling e :=
  ⟨ite_nonneg (G.nonneg e) le_rfl,by unfold fromRight; split; exacts [le_rfl,G.nonneg e]⟩

theorem decompose (e : E) :
    G.coupling e = active G s e + fromLeft G s e + fromRight G s e + constant G s e := by
  by_cases hl : s (G.left e) = none <;> by_cases hr : s (G.right e) = none <;>
    simp [active,fromLeft,fromRight,constant,hl,hr]

theorem shifted_inverse (p : XY.Charge V) (a : ℝ) (z : V → Circle) :
    shifted p⁻¹ (-a) z = shifted p a z := by
  simp [shifted,Imaginary.inv_charge,XY.re,XY.im]

variable {G s} {b : E → ℝ} {φ : V → ℝ}

theorem edge (h : Compatible G s b φ) (e : E) (z : V → Circle) :
    (G.coupling e : ℂ) * shifted (reduced G s e) (b e) z =
      (active G s e : ℂ) * shifted (G.charge e) (φ (G.right e) - φ (G.left e)) z +
        (fromLeft G s e : ℂ) * shifted (evaluation (G.left e)) 0 z +
        (fromRight G s e : ℂ) * shifted (evaluation (G.right e)) 0 z + constant G s e := by
  cases hl : s (G.left e) with
  | none =>
    rw [h.pin e (.inl hl)]
    cases hr : s (G.right e) with
    | none => simp [active,fromLeft,fromRight,constant,hl,hr,reduced,point,shifted,XY.re]
    | some r =>
      cases r <;> simp [active,fromLeft,fromRight,constant,hl,hr,reduced,point,shifted,
        Imaginary.inv_charge,XY.re]
  | some l =>
    cases hr : s (G.right e) with
    | none =>
      rw [h.pin e (.inr hr)]
      cases l <;> simp [active,fromLeft,fromRight,constant,hl,hr,reduced,point,shifted,
        Imaginary.inv_charge,XY.re]
    | some r =>
      obtain ⟨rfl,hb⟩ := h.free e l r hl hr
      rw [hb]
      cases l
      · simp [active,fromLeft,fromRight,constant,hl,hr,reduced,point,NonGaussian.Bridge.Graph.charge]
      · simp only [active,fromLeft,fromRight,constant,hl,hr,reduced,point,NonGaussian.Bridge.Graph.charge,
          Option.some_ne_none,ne_eq,not_false_eq_true,true_and,false_and,and_false,
          ↓reduceIte,Complex.ofReal_zero,zero_mul,add_zero]
        rw [← inv_div' (evaluation (G.left e)) (evaluation (G.right e)),shifted_inverse]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Fold
end
