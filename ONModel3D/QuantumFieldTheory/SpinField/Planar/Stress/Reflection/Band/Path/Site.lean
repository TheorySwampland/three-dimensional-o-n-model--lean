module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Gradient

/-! Joint variation of every incident bond when the magnitude at a single vertex varies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open Classical

namespace Network

variable {V E : Type} [DecidableEq V] (g : Network V E)

def rates (J : E → ℝ) (u : V → ℝ) (e : E) : ℝ :=
  J e * u (g.left e) * u (g.right e)

def other (x : V) (e : E) : V := if g.left e = x then g.right e else g.left e

def incident (J : E → ℝ) (x : V) (e : E) : ℝ :=
  if g.left e = x ∨ g.right e = x then J e else 0

def speed (J : E → ℝ) (u : V → ℝ) (x : V) (e : E) : ℝ :=
  g.incident J x e * u (g.other x e)

def LoopFree (J : E → ℝ) : Prop := ∀ e, g.left e = g.right e → J e = 0

omit [DecidableEq V] in
theorem rates_nonneg {J : E → ℝ} {u : V → ℝ} (hJ : 0 ≤ J) (hu : 0 ≤ u) :
    0 ≤ g.rates J u :=
  fun e => mul_nonneg (mul_nonneg (hJ e) (hu _)) (hu _)

theorem incident_nonneg {J : E → ℝ} (hJ : 0 ≤ J) (x : V) (e : E) :
    0 ≤ g.incident J x e := by
  unfold incident
  split
  · exact hJ e
  · exact le_rfl

theorem incident_ends (J : E → ℝ) (x : V) (e : E) (h : g.incident J x e ≠ 0) :
    g.Ends e x (g.other x e) := by
  by_cases hu : g.left e = x
  · exact Or.inl ⟨hu, by rw [other, ite_eq_left hu]⟩
  have hv : g.right e = x := by
    by_contra h'
    exact h (by simp [incident, hu, h'])
  exact Or.inr ⟨by rw [other, ite_eq_right hu], hv⟩

theorem speed_update {J : E → ℝ} (hl : g.LoopFree J) (x : V) (u : V → ℝ)
    (r : ℝ) (e : E) :
    g.speed J (Function.update u x r) x e = g.speed J u x e := by
  by_cases h : g.other x e = x
  · have he : g.incident J x e = 0 := by
      by_contra hn
      have hv := g.incident_ends J x e hn
      rw [h] at hv
      have hJ := hl e (by rcases hv with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> exact ha.trans hb.symm)
      exact hn (by simp [incident, hJ])
    simp [speed, he]
  · rw [speed, speed, Function.update_of_ne h]

theorem derivative_rates {J : E → ℝ} (hl : g.LoopFree J) (x : V)
    (u : V → ℝ) (r : ℝ) (e : E) :
    HasDerivAt (fun t => g.rates J (Function.update u x t) e) (g.speed J u x e) r := by
  by_cases ha : g.left e = x
  · by_cases hb : g.right e = x
    · have hJ := hl e (ha.trans hb.symm)
      simp only [rates, speed, incident, hJ, zero_mul, ha, hb, or_self, ↓reduceIte]
      exact hasDerivAt_const _ _
    · simpa [rates, speed, incident, other, ha, hb] using!
        ((hasDerivAt_id' r).const_mul (J e)).mul_const (u (g.right e))
  · by_cases hb : g.right e = x
    · simpa [rates, speed, incident, other, ha, hb] using!
        (hasDerivAt_id' r).const_mul (J e * u (g.left e))
    · simp [rates, speed, incident, ha, hb]
      exact hasDerivAt_const _ _

omit [DecidableEq V] in
theorem continuous_rates (J : E → ℝ) : Continuous (g.rates J) :=
  continuous_pi fun _ => (continuous_const.mul (continuous_apply _)).mul (continuous_apply _)

variable [Fintype V] [Fintype E] [DecidableEq E]

def marked (J : E → ℝ) (x z : V) (p : List (V × V)) (u : V → ℝ) : ℝ :=
  u x * g.partition (g.rates J u) ((x, z) :: p)

def advance (J : E → ℝ) (x z : V) (p : List (V × V)) (u : V → ℝ) : ℝ :=
  ∑ e, g.incident J x e * g.marked J (g.other x e) z p u

omit [DecidableEq V] in
theorem continuous_marked (J : E → ℝ) (x z : V) (p : List (V × V)) :
    Continuous (g.marked J x z p) :=
  (continuous_apply x).mul ((g.continuous_partition _).comp (g.continuous_rates J))

theorem continuous_advance (J : E → ℝ) (x z : V) (p : List (V × V)) :
    Continuous (g.advance J x z p) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (g.continuous_marked J _ z p)

end Network

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end
