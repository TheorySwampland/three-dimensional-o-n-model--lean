module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole.Bound
public import ONModel3D.StatisticalMechanics.LeeYang.Component
public import ONModel3D.StatisticalMechanics.LeeYang.PartDerivative
public import ONModel3D.StatisticalMechanics.LeeYang.Pair

/-! Along a hyperbolic line, a directional derivative lowers a root order by at most one. Rayleigh comparison on the same cone supplies the sign at all other points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole

open Polynomial Filter
open scoped Topology
variable {p q u v : ℝ[X]} {a b : ℝ} {m n : ℕ}

open StatisticalMechanics.LeeYang
open MvPolynomial (affineLineRestriction)
variable {ι : Type*} [Fintype ι] {P : MvPolynomial ι ℝ} {d : ℕ} {e w x : ι → ℝ}

theorem order_at_zero (hP : P.IsHomogeneous d) (he : P.HyperbolicAt e)
    (h : X^m ∣ affineLineRestriction x e P) (w : ι → ℝ) :
    X^(m-1) ∣ affineLineRestriction x e (dir w P) := by
  refine X_pow_dvd_iff.mpr fun i hi => ?_
  have hz : part P x (i+1) = 0 :=
    part_zero_of_dvd (fun v => dvd_line_of_hyperbolic hP he h v) (by omega)
  rw [← eval_part,part_dir,hz]
  simp [dir]

theorem order (hP : P.IsHomogeneous d) (he : P.HyperbolicAt e)
    (x w : ι → ℝ) (a : ℝ) :
    (X-C a)^((affineLineRestriction x e P).rootMultiplicity a - 1) ∣
      affineLineRestriction x e (dir w P) := by
  by_cases hz : affineLineRestriction x e (dir w P) = 0
  · rw [hz]; exact dvd_zero _
  have hz' : affineLineRestriction (x + a • e) e (dir w P) ≠ 0 := by
    intro h
    apply hz
    apply Polynomial.funext
    intro t
    have heval := congrArg (fun q : ℝ[X] => q.eval (t-a)) h
    simp only [line_eval,eval_zero,add_assoc,← add_smul,add_sub_cancel] at heval
    rw [line_eval,eval_zero]
    exact heval
  have hv := pow_rootMultiplicity_dvd (affineLineRestriction (x+a • e) e P) 0
  rw [map_zero,sub_zero,multiplicity_shift] at hv
  have hh := order_at_zero hP he hv w
  rw [← le_rootMultiplicity_iff hz,← multiplicity_shift (dir w P),le_rootMultiplicity_iff hz',
    map_zero,sub_zero]
  exact hh

theorem positive_line (hP : P.IsHomogeneous d)
    (hp : ∀ r t : ℝ, 0 < r → 0 < t → P.HyperbolicAt (r • w + t • e)) (x : ι → ℝ) :
    Positive (affineLineRestriction x e P) (affineLineRestriction x e (dir w P)) := by
  intro t ht
  rw [line_eval] at ht
  simp only [wr,derivative_line,eval_sub,eval_mul,line_eval,sub_nonneg]
  rw [mul_comm _ (MvPolynomial.eval _ (dir e (dir w P))),
    mul_comm (MvPolynomial.eval _ (dir e P))]
  exact rayleigh_pair hP hp ht

theorem line_bound (hd : 0 < d) (hP : P.IsHomogeneous d) (he : P.HyperbolicAt e)
    (hp : ∀ r t : ℝ, 0 < r → 0 < t → P.HyperbolicAt (r • w + t • e))
    (hx : MvPolynomial.eval x P ≠ 0) :
    Bounded (C (MvPolynomial.eval x P)⁻¹ * affineLineRestriction x e P).coeff
      (C (MvPolynomial.eval x P)⁻¹ * affineLineRestriction x e (dir w P)).coeff := by
  have hs := he.2 x
  have hn := line_ne_zero hP he x
  have hl : (affineLineRestriction x e (dir w P)).natDegree <
      (affineLineRestriction x e P).natDegree := by
    rw [hP.natDegree_affineLineRestriction_eq x e he.1]
    exact ((dir_homogeneous w hP).natDegree_affineLineRestriction_le x e).trans_lt (by omega)
  have h := resolve hs hn hl fun a ha =>
    local_positive hn ha (order hP he x w a) (positive_line hP hp x)
  refine (h.scale (inv_ne_zero hx)).bound (hs.C_mul _) ?_
  rw [eval_mul,eval_C,line_zero,inv_mul_cancel₀ hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole
end
