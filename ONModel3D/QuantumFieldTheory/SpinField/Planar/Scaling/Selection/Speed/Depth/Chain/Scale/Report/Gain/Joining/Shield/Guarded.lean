module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Deep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Roots
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pass from a coarse path count to exponential
screening for the tape in a drawing trial. Every finite phase
and prefix may use a separate approximating sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield

open Filter
open Real (exp)
open Shield.Tree (Grid expense steps)
open Draw (Task Tape)
open Trial (Joint)
open scoped Topology

variable {E : Type} [MetricSpace E] {G : Grid E} {d D α r : ℝ} {l h : ℕ}

theorem path_cost (hr : 1 ≤ r) (ha : 0 ≤ α) (hp : steps G * α ≤ exp (-1))
    (hD : 6*G.constant*α*exp 1 ≤ D) (hl : d*l ≤ (h:ℝ)+1) :
    6*expense G l r α h ≤ D*(1+(l:ℝ))^3*exp (-(d*l)) := by
  have hv : 0 < G.constant := G.positive
  have hu : 0 ≤ steps G * α := mul_nonneg (Tree.step_pos G).le ha
  have hvol : (1+(l:ℝ)/r)^3 ≤ (1+(l:ℝ))^3 :=
    pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
      (div_le_self (Nat.cast_nonneg _) hr)) _
  have hx : (steps G*α)^h ≤ exp 1*exp (-(d*l)) := by
    refine (pow_le_pow_left₀ hu hp _).trans ?_
    rw [← Real.exp_natCast_mul,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hl])
  calc
    _ ≤ 6*(G.constant*(1+(l:ℝ))^3*α*(exp 1*exp (-(d*l)))) := by
      unfold expense
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvol hv.le) ha) hx
        (pow_nonneg hu _) (by positivity)) (by norm_num)
    _ = (6*G.constant*α*exp 1)*(1+(l:ℝ))^3*exp (-(d*l)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD (by positivity)) (Real.exp_pos _).le

variable {X Θ U V C F : Type} [Fintype X] [Fintype Θ]
    {s m R R' p : ℕ} {W : Tape X Θ U V C F s m R} {J : Joint X Θ U V R' R}

theorem guarded (hr : 1 ≤ r) (ha : 0 ≤ α) (hp : steps G * α ≤ exp (-1))
    (hD : 6*G.constant*α*exp 1 ≤ D)
    (ht : ∀ t (e : Task s R), e.2.val ∈ box (3*R) →
      ∃ (ι : Type) (u : Filter ι) (q : ι → X → ℝ), u.NeBot ∧
        (∀ x, Tendsto (fun j => q j x) u (𝓝 (J.Q.mass x))) ∧
        ∀ᶠ j in u, ∃ h : ℕ, d*l ≤ (h:ℝ)+1 ∧
          Joining.Deep (q j) (W.ports p t e) e.2.val 0 l (6*expense G l r α h)) :
    W.Guarded J p l d D := by
  intro t e he
  obtain ⟨ι,u,q,hu,hq,h⟩ := ht t e he
  intro A Y Z _ f a g hf
  refine le_of_tendsto (Trace.cost_limit (S := Finset.univ)
    (fun x _ => hq x) (fun x _ => J.Q.positive x) f a g) ?_
  filter_upwards [h] with j hj
  obtain ⟨h,hl,hj⟩ := hj
  exact (hj f a g hf).trans (path_cost hr ha hp hD hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield
end
