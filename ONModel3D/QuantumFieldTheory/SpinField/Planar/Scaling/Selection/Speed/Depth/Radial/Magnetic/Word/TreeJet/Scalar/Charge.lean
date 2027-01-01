module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Chain.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Model
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the absolute reading and both wall predictions on the same finite alphabet. Lift the three prices by summing over the scaled coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

namespace Scalar

variable {I J : Type} [Fintype I] [Fintype J]
    {k n : ℕ} {r q δ ε η M C₀ K : ℝ} {v : Direction}

structure Charge (I : Type) [Fintype I] where
  μ : I → ℝ
  positive : ∀ i, 0 ≤ μ i
  total : ∑ i, μ i = 1
  inner : (I → ℝ) → ℝ
  outer : (I → ℝ) → ℝ
  inner_pos : ∀ f, 0 ≤ inner f
  outer_pos : ∀ f, 0 ≤ outer f
  inner_sub : ∀ f g, inner f ≤ inner g + inner (f-g)
  outer_sub : ∀ f g, outer f ≤ outer g + outer (f-g)

def slice (r : ℝ) (f : I → Direction) (n : ℕ) := fun i => observe n r (f i)

theorem norm_slices (k : ℕ) (r : ℝ) (v : Direction) :
    testNorm k r v = ∑ n ∈ range (k+1), |observe n r v| := by
  rw [testNorm,radius_eq]
  refine sum_congr rfl fun n _ => ?_
  rw [realNorm_eq,show observe n r v = r^n * coeff n v from rfl,abs_mul,abs_pow,mul_comm]

omit [Fintype I] in
theorem slice_bound {f : I → Direction} (h : ∀ i, testNorm k r (f i) ≤ K)
    (hn : n ∈ range (k+1)) (i : I) : |slice r f n i| ≤ K :=
  (single_le_sum (f := fun n => |observe n r (f i)|) (fun _ _ => abs_nonneg _) hn).trans
    ((norm_slices ..).symm.trans_le (h i))

def lift (k : ℕ) (r : ℝ) (H : (I → ℝ) → ℝ) (f : I → Direction) :=
  ∑ n ∈ range (k+1), H (slice r f n)

namespace Charge

variable (D : Charge I)

def mean (f : I → ℝ) := ∑ i, D.μ i * f i

def absMean (f : I → ℝ) := D.mean (fun i => |f i|)

def mass (k : ℕ) (r : ℝ) (f : I → Direction) := D.mean (fun i => testNorm k r (f i))

def near (k : ℕ) (r : ℝ) := lift k r D.inner

def far (k : ℕ) (r : ℝ) := lift k r D.outer

def Domination (M : ℝ) :=
  ∀ f, D.inner f ≤ M*D.absMean f ∧ D.outer f ≤ M*D.absMean f

end Charge

end Scalar

namespace Scalar.Charge

variable {I : Type} [Fintype I] {K M : ℝ}

variable (D : Charge I)

theorem mean_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : D.mean f ≤ D.mean g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (D.positive i)

theorem mean_bound {f : I → ℝ} (h : ∀ i, f i ≤ K) : D.mean f ≤ K :=
  (D.mean_mono h).trans_eq (by rw [mean,← sum_mul,D.total,one_mul])

theorem mean_nonneg {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ D.mean f :=
  sum_nonneg fun i _ => mul_nonneg (D.positive i) (h i)

theorem absMean_pos (f : I → ℝ) : 0 ≤ D.absMean f :=
  D.mean_nonneg fun _ => abs_nonneg _

theorem mass_pos (k : ℕ) (r : ℝ) (f : I → Direction) : 0 ≤ D.mass k r f :=
  D.mean_nonneg fun _ => apply_nonneg ..

theorem near_pos (k : ℕ) (r : ℝ) (f : I → Direction) : 0 ≤ D.near k r f := by
  unfold near lift
  exact sum_nonneg fun _ _ => D.inner_pos _

theorem far_pos (k : ℕ) (r : ℝ) (f : I → Direction) : 0 ≤ D.far k r f := by
  unfold far lift
  exact sum_nonneg fun _ _ => D.outer_pos _

theorem sum_mean (k : ℕ) (r : ℝ) (f : I → Direction) :
    lift k r D.absMean f = D.mass k r f := by
  simp only [lift,absMean,mass,mean,norm_slices,mul_sum,slice]
  rw [sum_comm]

theorem mass_sub (k : ℕ) (r : ℝ) (f g : I → Direction) :
    D.mass k r f ≤ D.mass k r g + D.mass k r (f-g) := by
  unfold mass mean
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add]
  simp only [Pi.sub_apply]
  have h := map_add_le_add (testNorm k r) (g i) (f i-g i)
  rw [add_comm,sub_add_cancel] at h
  exact mul_le_mul_of_nonneg_left h (D.positive _)

end Scalar.Charge

namespace Scalar.Charge

variable {I : Type} [Fintype I] {K M : ℝ}

variable {D : Charge I}

theorem Domination.price (h : D.Domination M) (k : ℕ) (r : ℝ) (f : I → Direction) :
    D.near k r f ≤ M*D.mass k r f ∧ D.far k r f ≤ M*D.mass k r f := by
  rw [← D.sum_mean,lift,mul_sum]
  unfold near far lift
  exact ⟨sum_le_sum fun _ _ => (h _).1,sum_le_sum fun _ _ => (h _).2⟩

theorem Domination.change (h : D.Domination M) (k : ℕ) (r : ℝ) (f g : I → Direction) :
    D.near k r f ≤ D.near k r g + M*D.mass k r (f-g) ∧
    D.far k r f ≤ D.far k r g + M*D.mass k r (f-g) := by
  have hs (i : ℕ) : slice r f i - slice r g i = slice r (f-g) i := by
    funext a
    simp only [slice,Pi.sub_apply,map_sub]
  obtain ⟨h₁,h₂⟩ := h.price k r (f-g)
  refine ⟨le_trans ?_ (add_le_add le_rfl h₁),le_trans ?_ (add_le_add le_rfl h₂)⟩
  · unfold near lift
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by rw [← hs]; exact D.inner_sub _ _
  unfold far lift
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [← hs]; exact D.outer_sub _ _

end Scalar.Charge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
