module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Polar.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Frechet
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Smoothness of a finite angular kernel gives differentiability of its
Hilbert-valued realizations along each coordinate circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Polar

open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry Stress.Insertion.Radial
open Matrix Polynomial Real
open scoped InnerProductSpace Topology ContDiff

variable {i j : Fin 3} {x y : Point 2}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F H : Point 2 → E} {s : Finset ℕ} {a c : ℕ → ℝ}

def Expansion (F H : Point 2 → E) (s : Finset ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ x y, radius x = 1 → radius y = 1 →
    ⟪F x,H y⟫_ℝ = ∑ l ∈ s, c l * leg l (x ⬝ᵥ y)

omit [CompleteSpace E] in
theorem Expansion.symm (h : Expansion F H s c) : Expansion H F s c := by
  intro x y hx hy
  rw [real_inner_comm,h _ _ hy hx,dotProduct_comm]

theorem leg_smooth (l : ℕ) : ContDiff ℝ ∞ (leg l) := by
  exact (contDiff_aeval (𝕜 := ℝ) (shiftedLegendre l) ∞).comp
    (show ContDiff ℝ ∞ (fun t : ℝ => (1-t)/2) by fun_prop)

theorem Expansion.smooth (h : Expansion F F s a) (hx : radius x = 1) (hij : i ≠ j) :
    ContDiff ℝ ∞ (fun t => F (plane i j t x)) := by
  let f := fun t => F (plane i j t x)
  have hg : Gram.Smooth f Set.univ := by
    refine ⟨isOpen_univ,fun v _ w _ => ?_⟩
    have he : (fun z : ℝ × ℝ => ⟪f z.1,f z.2⟫_ℝ) =
        fun z => ∑ l ∈ s, a l * leg l (plane i j z.1 x ⬝ᵥ plane i j z.2 x) :=
      funext fun _ => h _ _ (plane_unit hij _ hx) (plane_unit hij _ hx)
    rw [he]
    apply ContDiff.contDiffAt
    refine ContDiff.sum fun l _ => contDiff_const.mul ((leg_smooth l).comp ?_)
    simp only [plane,dotProduct,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  exact contDiff_iff_contDiffAt.mpr fun v => hg.contDiffAt (Set.mem_univ v)

omit [CompleteSpace E] in
theorem twice_inner {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (v : E) :
    ⟪deriv (deriv f) 0,v⟫_ℝ = deriv (deriv (fun t => ⟪f t,v⟫_ℝ)) 0 := by
  have he (g : ℝ → E) (hg : ContDiff ℝ ∞ g) :
      deriv (fun t => ⟪g t,v⟫_ℝ) = (fun t => ⟪deriv g t,v⟫_ℝ) := by
    funext t
    rw [deriv_inner_apply ℝ (hg.differentiable (by simp) t) (differentiableAt_const v),
      deriv_const,inner_zero_right,zero_add]
  rw [he f hf,he (deriv f) (contDiff_infty_iff_deriv.mp hf).2]

theorem twice_sum (s : Finset ℕ) (c : ℕ → ℝ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ l, ContDiff ℝ ∞ (g l)) :
    deriv (deriv (fun t => ∑ l ∈ s, c l * g l t)) 0 =
      ∑ l ∈ s, c l * deriv (deriv (g l)) 0 := by
  have he (f : ℕ → ℝ → ℝ) (hf : ∀ l, ContDiff ℝ ∞ (f l)) :
      deriv (fun t => ∑ l ∈ s, c l * f l t) =
        fun t => ∑ l ∈ s, c l * deriv (f l) t := by
    funext t
    exact (HasDerivAt.fun_sum fun l _ =>
      ((hf l).differentiable (by simp) t).hasDerivAt.const_mul (c l)).deriv
  rw [he g hg,he (fun l => deriv (g l)) (fun l => (contDiff_infty_iff_deriv.mp (hg l)).2)]

def acceleration (F : Point 2 → E) (x : Point 2) (i j : Fin 3) :=
  deriv (deriv (fun s => F (plane i j s x))) 0

theorem Expansion.arc (h : Expansion F H s c) (ha : Expansion F F s a)
    (hx : radius x = 1) (hy : radius y = 1) (hij : i ≠ j) :
    ⟪acceleration F x i j,H y⟫_ℝ = ∑ l ∈ s, c l * curvature l x y i j := by
  let g := fun l t => leg l (plane i j t x ⬝ᵥ y)
  have hg (l) : ContDiff ℝ ∞ (g l) := by
    unfold g
    refine (leg_smooth l).comp ?_
    simp only [plane_dot]
    fun_prop
  have he : (fun t => ⟪F (plane i j t x),H y⟫_ℝ) =
      fun t => ∑ l ∈ s, c l * g l t :=
    funext fun _ => h _ _ (plane_unit hij _ hx) hy
  rw [acceleration,twice_inner (ha.smooth hx hij),he,twice_sum s c g hg]
  exact Finset.sum_congr rfl fun l _ => congrArg (c l * ·) (leg_twice l x y i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Polar
end
