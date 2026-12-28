module

public import ONModel3D.StatisticalMechanics.Stiffness.Mark.PathLinear

/-!
# Marked paths between two source profiles

The amplitude sweeps at distinct vertices commute. By uniqueness
of the path equation, two successive path extractions commute as
well, including when both paths visit the same vertex.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd

open StatisticalMechanics Stiffness FixedCenter.Large.Wick
open MeasureTheory Filter
open scoped Topology InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ}
    {p q a b : V → ℝ} {f g : (V → ℝ) → ℝ}

/-- Sum paths with weights p and q at the two ends, acting on an
arbitrary remaining radial integral. -/
def bridge (J : V → V → ℝ) (p q : V → ℝ) (f : (V → ℝ) → ℝ) (r : V → ℝ) : ℝ :=
  ∑ i, p i * path J (fun j t => q j * f t) i r

theorem continuous_bridge (J : V → V → ℝ) (p q : V → ℝ) (hf : Continuous f) :
    Continuous (bridge J p q f) :=
  continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_path (fun _ => continuous_const.mul hf) i)

theorem bridge_const (J : V → V → ℝ) (p q : V → ℝ) (c : ℝ) (hf : Continuous f) :
    bridge J p q (fun t => c * f t) = fun r => c * bridge J p q f r := by
  funext r
  unfold bridge
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (fun j t => q j * (c * f t)) = fun j t => c * (q j * f t) :=
    funext fun _ => funext fun _ => mul_left_comm ..
  rw [h, Mark.path_const_mul (g := fun j t => q j * f t) c (fun _ => continuous_const.mul hf), mul_left_comm]

private theorem sweep_path (k : V) {g : V → (V → ℝ) → ℝ} (hg : ∀ i, Continuous (g i))
    (i : V) :
    sweep k (path J g i) = path J (fun j => sweep k (g j)) i := by
  have hp (j : V) := continuous_path (J := J) hg j
  refine path_unique (fun j => continuous_sweep k (hg j))
    (f := fun j => sweep k (path J g j)) (fun j => continuous_sweep k (hp j)) ?_ i
  intro j
  rw [path_eq hg j, sweep_comm k j (Mark.continuous_step hg hp j)]
  rw [sweep_add (g := fun r => ∑ x, J j x * path J g x r) k (hg j) (continuous_finsetSum _ fun x _ => continuous_const.mul (hp x)),
    sweep_sum (f := fun x r => J j x * path J g x r) k Finset.univ (fun x => continuous_const.mul (hp x))]
  simp only [sweep_const_mul]

private theorem bridge_sweep (J : V → V → ℝ) (p q : V → ℝ) (i : V) (hf : Continuous f) :
    bridge J p q (sweep i f) = sweep i (bridge J p q f) := by
  unfold bridge
  have hc (k : V) := continuous_path (J := J)
    (g := fun j t => q j * f t) (fun _ => continuous_const.mul hf) k
  rw [sweep_sum (f := fun k r => p k * path J (fun j t => q j * f t) k r) i Finset.univ (fun k => continuous_const.mul (hc k))]
  simp only [sweep_const_mul, sweep_path (g := fun j t => q j * f t) i (fun _ => continuous_const.mul hf)]

theorem bridge_add (J : V → V → ℝ) (p q : V → ℝ) (hf : Continuous f)
    (hg : Continuous g) :
    bridge J p q (fun r => f r + g r) = fun r => bridge J p q f r + bridge J p q g r := by
  funext r
  unfold bridge
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_add, Mark.path_add (g := fun j t => q j * f t) (h := fun j t => q j * g t) (fun _ => continuous_const.mul hf)
    (fun _ => continuous_const.mul hg)]

private theorem bridge_sum (J : V → V → ℝ) (p q c : V → ℝ) {g : V → (V → ℝ) → ℝ}
    (hg : ∀ j, Continuous (g j)) :
    bridge J p q (fun r => ∑ j, c j * g j r) = fun r => ∑ j, c j * bridge J p q (g j) r := by
  have he (j : V) := bridge_const J p q (c j) (hg j)
  funext r
  simp_rw [← fun j => congrFun (he j) r]
  unfold bridge
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum]
  rw [Mark.path_sum (g := fun j k t => q k * (c j * g j t)) Finset.univ
    (fun j _ => continuous_const.mul (continuous_const.mul (hg j))), Finset.mul_sum]

private theorem bridge_path (p q : V → ℝ) {g : V → (V → ℝ) → ℝ}
    (hg : ∀ i, Continuous (g i)) (i : V) :
    bridge J p q (path J g i) = path J (fun j => bridge J p q (g j)) i := by
  have hp (j : V) := continuous_path (J := J) hg j
  refine path_unique (fun j => continuous_bridge J p q (hg j))
    (f := fun j => bridge J p q (path J g j)) (fun j => continuous_bridge J p q (hp j)) ?_ i
  intro j
  rw [path_eq hg j, bridge_sweep J p q j (Mark.continuous_step hg hp j),
    bridge_add (g := fun r => ∑ x, J j x * path J g x r) J p q (hg j) (continuous_finsetSum _ fun x _ => continuous_const.mul (hp x)),
    bridge_sum J p q (J j) hp]

theorem bridge_comm (J : V → V → ℝ) (p q a b : V → ℝ) (hf : Continuous f) :
    bridge J p q (bridge J a b f) = bridge J a b (bridge J p q f) := by
  have hc (j : V) := continuous_path (J := J) (g := fun k t => b k * f t)
    (fun _ => continuous_const.mul hf) j
  refine (bridge_sum J p q a hc).trans ?_
  have h (j : V) : bridge J p q (path J (fun k t => b k * f t) j) =
      path J (fun k t => b k * bridge J p q f t) j := by
    rw [bridge_path (g := fun k t => b k * f t) p q (fun _ => continuous_const.mul hf)]
    simp only [bridge_const J p q _ hf]
  simp only [h]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd
end
