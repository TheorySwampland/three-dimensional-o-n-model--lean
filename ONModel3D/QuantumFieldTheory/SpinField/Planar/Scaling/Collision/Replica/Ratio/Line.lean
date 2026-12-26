module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Ratio.Derivative
import Mathlib.Analysis.Calculus.MeanValue

/-! Varying the vertical action inserts a factor of two at every
differentiated edge, since each orientation has the specified rate.
The formulas hold on the entire real line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Ratio

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open XY (decrease fourier evaluation)
open XY.Current (cosineProduct)

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)

def edge (i : I) := evaluation (true,i) / evaluation (false,i)

def link (u : I → ℝ) (i : I) :=
  fourier (double g 0 le_rfl).charge (coupling g u) (edge i)

def covariance (u : I → ℝ) (i j : I) :=
  cosineProduct (double g 0 le_rfl).charge (coupling g u) (edge i) (edge j) -
    link g u i * link g u j

private def direction (u : I → ℝ) : (Bool × E) ⊕ I → ℝ :=
  Sum.elim (fun _ => 0) (fun i => -(2 * u i))

omit [Fintype I] [Fintype E] in
private theorem adjust (u v : I → ℝ) (s : ℝ) :
    decrease (coupling g u) (direction v) s = coupling g (u + s • v) := by
  funext e
  rcases e with e|i
  · simp [decrease,direction,coupling]
  · simp [decrease,direction,coupling]
    ring

private theorem mass_partition (u : I → ℝ) :
    mass g u = XY.partition (double g 0 le_rfl).charge (coupling g u) 1 / vacuum g 1 ^ 2 := by
  rw [mass,physical_signed,Arm.labels_nil,div_one,XY.coefficient_one]

theorem log_mass_deriv (u v : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.log (mass g (u + s • v)))
      (∑ i, 2 * v i * link g (u + t • v) i) t := by
  have h := (XY.log_partition_deriv (double g 0 le_rfl).charge (coupling g u)
    (direction v) 1 t).sub_const (Real.log (vacuum g 1 ^ 2))
  simp only [mass_partition,Real.log_div (XY.partition_pos _ _ _).ne'
    (pow_ne_zero _ (vacuum_pos _ _).ne')]
  simp only [adjust] at h
  simpa only [Pi.one_apply,← XY.fourier_eq,Fintype.sum_sum_type,
    direction,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,zero_add,
    neg_mul,Finset.sum_neg_distrib,neg_neg] using! h

theorem link_deriv (u v : I → ℝ) (i : I) (t : ℝ) :
    HasDerivAt (fun s : ℝ => link g (u + s • v) i)
      (∑ j, 2 * v j * covariance g (u + t • v) i j) t := by
  have h := fourier_deriv (double g 0 le_rfl).charge (coupling g u) (direction v) (edge i) t
  simp only [adjust] at h
  simpa only [Fintype.sum_sum_type,direction,Sum.elim_inl,Sum.elim_inr,
    zero_mul,Finset.sum_const_zero,zero_add,neg_mul,Finset.sum_neg_distrib,neg_neg] using! h

theorem increment {f f' : ℝ → ℝ} {C : ℝ} (h : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, f' t ≤ C) : f 1 - f 0 ≤ C := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one
    (continuous_iff_continuousAt.mpr fun x => (h x).continuousAt).continuousOn
    (fun x _ => h x)
  simpa only [he,sub_zero,div_one] using hb t (Set.Ioo_subset_Icc_self ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Ratio
end
