module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Radius

/-! The radial derivative of an arbitrary signed charge. For each
choice of orientation use only outgoing steps, paying the signed
charge at the vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open StatisticalMechanics PhaseDiagram
open NonGaussian.Bridge Sector
open XY (evaluation coefficient)
open XY.Current (ratePower monomial)

variable {V E : Type} [Fintype V] [Fintype E] (g : NonGaussian.Bridge.Graph V E)

open Filter
open scoped Topology

variable [DecidableEq V]

def current (A : V → ℤ) (x : V) (q : V → ℝ) : ℝ :=
  ∑ y, g.jump x y * (Real.sqrt (q x) * Real.sqrt (q y) * value g (A - unit x + unit y) q)

theorem current_deriv (A : V → ℤ) (x : V) {q : V → ℝ} (hq : ∀ y, 0 < q y) :
    HasDerivAt (fun t => value g A (Function.update q x t))
      ((current g A x q - (A x : ℝ) * value g A q / 2) / q x) (q x) := by
  let p (y : V) := (A y).toNat
  let n (y : V) := (-A y).toNat
  have he (y : V) : (p y : ℤ) - n y = A y := by dsimp only [p,n]; omega
  have hr : (p x : ℝ) - n x = A x := by exact_mod_cast he x
  let w (t : ℝ) := ratePower (Real.sqrt ∘ Function.update q x t) (p+n)
  have hw : w (q x) = ratePower (Real.sqrt ∘ q) (p+n) := by
    simp only [w,Function.update_eq_self]
  have hp : 0 < w (q x) := by
    rw [hw,ratePower]
    exact Finset.prod_pos fun y _ => pow_pos (Real.sqrt_pos.mpr (hq y)) _
  have hd := (Susceptibility.Average.Degree.tagged_derivative g
    (show 0 ≤ q from fun y => (hq y).le) p (n + tag x) x).hasDerivAt (Ici_mem_nhds (hq x))
  have ht : n + tag x - Pi.single x 1 = n := by
    change n + tag x - tag x = _
    funext i
    exact Nat.add_sub_cancel _ _
  have hb : tagged g q p n = w (q x) * value g A q := by
    rw [tagged,legs _ _ _ he,hw,ratePower_add,value]
  have hm : (∑ y, g.jump x y * tagged g q (p + Pi.single y 1) (n + tag x)) =
      w (q x) * current g A x q := by
    rw [hw,current,Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show (Pi.single y 1 : V → ℕ) = tag y from rfl,tagged_product g he,mul_left_comm]
  rw [ht,hb,hm,Pi.add_apply,show tag x x = 1 by simp [tag],Nat.cast_add,Nat.cast_one] at hd
  let f (t : ℝ) := value g A (Function.update q x t)
  have hf : f (q x) = value g A q := by simp [f]
  rw [← hr,← hf]
  refine remove (f := f) (hq x) hp ?_ ?_
  · rw [hw]
    simpa only [Pi.add_apply,Nat.cast_add] using amplitude_deriv (p+n) q x (hq x)
  · rw [hf]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (hq x)] with t ht
    have hv := tagged_diagonal g he x (q := Function.update q x t) (by simpa using ht.le)
    rw [Function.update_self] at hv
    exact hv.symm

theorem reverse_deriv (A : V → ℤ) (x : V) {q : V → ℝ} (hq : ∀ y, 0 < q y) :
    HasDerivAt (fun t => value g A (Function.update q x t))
      ((current g (-A) x q + (A x : ℝ) * value g A q / 2) / q x) (q x) := by
  simpa only [value_neg,Pi.neg_apply,Int.cast_neg,neg_mul,neg_div,sub_neg_eq_add] using
    current_deriv g (-A) x hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
end
