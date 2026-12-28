module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Killing.Equation

/-!
# Vanishing of third derivatives in dimension three
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single.Killing

open QFTInfra.Foundation QFTInfra.CFT
open scoped ContDiff


variable {V U : Point 2 → Point 2}

/-- Second coordinate derivatives of the scalar rate. -/
def bend (V : Point 2 → Point 2) (b d : Fin 3) := along d (along b (rate V))

theorem third (hk : Killing V) (hV : ContDiff ℝ ∞ V) (a b c d : Fin 3) (x : Point 2) :
    along d (along c (slot V a b)) x =
      delta a b * bend V c d x + delta a c * bend V b d x - delta b c * bend V a d x := by
  have h := funext (hessian hk hV a b c)
  have hg (i) := smooth_along (smooth_rate hV) i
  have hs (i j k) : ContDiff ℝ ∞ (fun z => delta i j * along k (rate V) z) :=
    contDiff_const.mul (hg k)
  rw [h, along_sub ((hs a b c).add (hs a c b)) (hs b c a),
    along_add (hs a b c) (hs a c b), along_mul (hg c), along_mul (hg b), along_mul (hg a)]
  rfl

theorem interchange (hk : Killing V) (hV : ContDiff ℝ ∞ V) (a b c d : Fin 3) (x : Point 2) :
    delta a c * bend V b d x - delta b c * bend V a d x =
      delta a d * bend V b c x - delta b d * bend V a c x := by
  have he := along_comm (smooth_slot hV a b) d c x
  have hs : bend V d c x = bend V c d x := along_comm (smooth_rate hV) c d x
  rw [third hk hV a b c d, third hk hV a b d c, hs] at he
  linarith only [he]

theorem diagonal (hk : Killing V) (hV : ContDiff ℝ ∞ V) {a b : Fin 3}
    (h : a ≠ b) (x : Point 2) : bend V b b x = -bend V a a x := by
  simpa [delta,h,h.symm] using interchange hk hV a b a b x

theorem bend_zero (hk : Killing V) (hV : ContDiff ℝ ∞ V) (b d : Fin 3) (x : Point 2) :
    bend V b d x = 0 := by
  by_cases he : b = d
  · subst d
    obtain ⟨i,j,hi,hj,hij⟩ := (show ∀ t : Fin 3, ∃ i j : Fin 3,
      i ≠ t ∧ j ≠ t ∧ i ≠ j by decide) b
    linarith only [diagonal hk hV hi x, diagonal hk hV hj x, diagonal hk hV hij x]
  obtain ⟨a,hb,hd⟩ := (show ∀ u v : Fin 3, ∃ a : Fin 3, a ≠ u ∧ a ≠ v by decide) b d
  simpa [delta,hb.symm,hd,he] using interchange hk hV a b a d x

/-- Every third coordinate derivative of a component vanishes. -/
theorem third_zero (hk : Killing V) (hV : ContDiff ℝ ∞ V) (a b c d : Fin 3) (x : Point 2) :
    along d (along c (slot V a b)) x = 0 := by
  simp [third hk hV, bend_zero hk hV]

theorem rate_gradient (hk : Killing V) (hV : ContDiff ℝ ∞ V) (a : Fin 3) (x : Point 2) :
    along a (rate V) x = along a (rate V) 0 := by
  have he : along a (rate V) = fun _ => along a (rate V) 0 := by
    refine equal (smooth_along (smooth_rate hV) a) contDiff_const rfl ?_
    intro b y
    change bend V a b y = _
    rw [bend_zero hk hV]
    simp [along]
  exact congrFun he x

/-- The field is determined by its value, its Jacobian and the
gradient of its scalar rate at the origin. -/
theorem unique (hk : Killing V) (hV : ContDiff ℝ ∞ V)
    (hl : Killing U) (hU : ContDiff ℝ ∞ U) (h₀ : V 0 = U 0)
    (h₁ : ∀ a b, jac V 0 a b = jac U 0 a b)
    (h₂ : ∀ a, along a (rate V) 0 = along a (rate U) 0) :
    V = U := by
  have hg (a x) : along a (rate V) x = along a (rate U) x :=
    (rate_gradient hk hV a x).trans ((h₂ a).trans (rate_gradient hl hU a x).symm)
  have hs (a b) : slot V a b = slot U a b := by
    refine equal (smooth_slot hV a b) (smooth_slot hU a b) (h₁ a b) ?_
    intro c x
    rw [hessian hk hV, hessian hl hU, hg, hg, hg]
  funext x a
  have he : (fun z => V z a) = (fun z => U z a) :=
    equal (contDiff_pi.mp hV a) (contDiff_pi.mp hU a) (congrFun h₀ a)
      (fun b y => congrFun (hs a b) y)
  exact congrFun he x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single.Killing
end
