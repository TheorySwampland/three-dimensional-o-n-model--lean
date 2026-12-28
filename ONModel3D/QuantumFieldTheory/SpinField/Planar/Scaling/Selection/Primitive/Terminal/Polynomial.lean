module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Terminal.Direction

/-! Build the endpoint test polynomials from the restrictions of the
scalar observations to the stationary base. Each finite order involves
only finitely many differentiations of the observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal

open PowerSeries Selection.Valuation
open UniqueCFT.Rigidity.Approx (convergent)

variable {ι α : Type} [Fintype ι] (T : Observation ι α) (g : α → convergent ι)

def variableSpeed (n : ℕ) (i : ι) (j : ℕ) : AnalyticDirection ι n :=
  if h : j < n then MvPolynomial.X (i,⟨j,h⟩) else 0

def Observation.polynomial (T : Observation ι α) (g : α → convergent ι) (n : ℕ) :
    ℕ → α → AnalyticDirection ι n
  | 0, z => MvPolynomial.C (g z)
  | m+1, z => MvPolynomial.C (algebraMap ℂ (convergent ι) ((m:ℂ)+1)⁻¹) *
      ∑ i, ∑ j : Fin (m+1), T.polynomial g n j.val (T.shift z i) *
        variableSpeed n i (m-j.val)
termination_by m => m
decreasing_by exact j.isLt

private theorem integrate (x : Plane) (m : ℕ) :
    coeff (m+1) x = C ((m:ℂ)+1)⁻¹ * coeff m (derivative x) := by
  have h : (m:ℂ)+1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [coeff_derivative,mul_comm (coeff (m+1) x),← mul_assoc,
    show (m:Series)+1 = C ((m:ℂ)+1) by rw [map_add,map_natCast,map_one],
    ← map_mul,inv_mul_cancel₀ h,map_one,one_mul]

variable {n : ℕ} (a : Arc ι) (v : ι × Fin n → Series)

theorem Observation.evaluate {Y : α → Plane}
    (hb : ∀ z, constantCoeff (Y z) = a (inclusion ι (g z)))
    (hd : ∀ z, derivative (Y z) = ∑ i, Y (T.shift z i) * speed v i)
    (z : α) (m : ℕ) :
    coeff m (Y z) = MvPolynomial.eval₂Hom a.toRingHom v
      (MvPolynomial.map (inclusion ι) (T.polynomial g n m z)) := by
  let u := (MvPolynomial.eval₂Hom a.toRingHom v).comp (MvPolynomial.map (inclusion ι))
  have hv (i : ι) (j : ℕ) : u (variableSpeed n i j) = coeff j (speed v i) := by
    simp only [u,variableSpeed,speed,coeff_mk,RingHom.comp_apply]
    split
    · rw [MvPolynomial.map_X,MvPolynomial.eval₂Hom_X']
    rw [map_zero,map_zero]
  have hc (c : ℂ) : u (MvPolynomial.C (algebraMap ℂ (convergent ι) c)) = C c := by
    rw [RingHom.comp_apply,MvPolynomial.map_C,MvPolynomial.eval₂Hom_C]
    exact a.commutes c
  change _ = u (T.polynomial g n m z)
  induction m using Nat.strong_induction_on generalizing z with
  | ind m ih =>
    cases m with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply,hb,polynomial,RingHom.comp_apply,
        MvPolynomial.map_C,MvPolynomial.eval₂Hom_C]
      rfl
    | succ m =>
      rw [integrate,hd,map_sum,polynomial,map_mul,hc,map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,map_sum]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul,ih _ j.isLt,hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal
end
