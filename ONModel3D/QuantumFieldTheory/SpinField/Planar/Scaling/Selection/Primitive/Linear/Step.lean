module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Linear.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Linear.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Linear.Column
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Truncate the unknown correction strictly before degree n.
The defect at degree r+k+n is exactly the diagonal linear map applied
to the missing coefficient. Higher coefficients drop out because all
lower orders of the column responses vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Linear

open PowerSeries Selection.Terminal

variable {ι α : Type} [Fintype ι]

def cut (p : ι → Series) (U : Matrix ι ι Series) (v : ι → Series) (r n : ℕ) (i : ι) : Series :=
  p i + X^r * ∑ j, U i j * part n (v j)

theorem cut_arc (p : ι → Series) (U : Matrix ι ι Series) (v : ι → Series) {r : ℕ} (hr : 0 < r)
    (hp : ∀ i, constantCoeff (p i) = 0) (n : ℕ) :
    ∃ b : Arc ι, ∀ i, b (MvPowerSeries.X i) = cut p U v r n i := by
  have hc (i) : constantCoeff (cut p U v r n i) = 0 := by
    rw [cut,map_add,hp,map_mul,map_pow,constantCoeff_X,zero_pow hr.ne',zero_mul,add_zero]
  have hs := MvPowerSeries.hasSubst_of_constantCoeff_zero hc
  exact ⟨MvPowerSeries.substAlgHom hs,MvPowerSeries.substAlgHom_X hs⟩

theorem window (p : ι → Series) (U : Matrix ι ι Series) (v : ι → Series) (r n k : ℕ) (i : ι) :
    cut p U v r (n+(k+1)) i - cut p U v r n i =
      ∑ x : Fin (k+1) × ι, coeff (n+x.1.val) (v x.2) •
        (X^(r+n+x.1.val) * U i x.2) := by
  rw [cut,cut,add_sub_add_left_eq_sub,← mul_sub,← Finset.sum_sub_distrib,
    Finset.mul_sum,Fintype.sum_prod_type,Finset.sum_comm (s := (Finset.univ : Finset (Fin (k+1))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub,part,part,Finset.sum_range_add,add_sub_cancel_left,Finset.mul_sum,
    Finset.mul_sum,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_eq_C_mul]
  ring

variable {p v : ι → Series} {U : Matrix ι ι Series} {r k n N : ℕ} {a b : Arc ι}

theorem cut_close (ha : ∀ i, a (MvPowerSeries.X i) = p i + X^r * ∑ j, U i j * v j)
    (n : ℕ) (i : ι) :
    X^(r+n) ∣ a (MvPowerSeries.X i) - cut p U v r n i := by
  rw [ha,cut,add_sub_add_left_eq_sub,← mul_sub,pow_add,← Finset.sum_sub_distrib]
  refine mul_dvd_mul (dvd_refl _) (Finset.dvd_sum fun j _ => ?_)
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (tail n _) _

theorem step_response (T : Observation ι α) (z : α) (c : ι → ℕ → Arc ι)
    (hc : ∀ j M i, c j M (MvPowerSeries.X i) - a (MvPowerSeries.X i) = X^(M+1) * U i j)
    (hl : ∀ j, ∀ l < k, ∀ M ≥ k, delta T a z (c j) l M = 0)
    (ha : ∀ i, a (MvPowerSeries.X i) = p i + X^r * ∑ j, U i j * v j)
    (hb : ∀ i, b (MvPowerSeries.X i) = cut p U v r n i)
    (hN : N+1 = r+n) (hk : k ≤ N) :
    coeff (r+n+k) (T.lift a z - T.lift b z) =
      ∑ j, coeff n (v j) * delta T a z (c j) k N := by
  let G := Fin (k+1) × ι
  let d (x : G) := c x.2 (N+x.1.val)
  let w (x : G) := coeff (n+x.1.val) (v x.2)
  have he (x : G) (i) : d x (MvPowerSeries.X i) - a (MvPowerSeries.X i) =
      X^(r+n+x.1.val) * U i x.2 := by
    unfold d
    rw [hc,show N+x.1.val+1 = r+n+x.1.val by omega]
  have hd (x : G) (i) : X^(r+n) ∣ d x (MvPowerSeries.X i) - a (MvPowerSeries.X i) := by
    rw [he,pow_add X (r+n) x.1.val,mul_assoc]
    exact dvd_mul_right _ _
  have hx (i) : X^(r+n+k+1) ∣ b (MvPowerSeries.X i) - a (MvPowerSeries.X i) -
      ∑ x, (-w x) • (d x (MvPowerSeries.X i) - a (MvPowerSeries.X i)) := by
    simp only [he,hb,neg_smul,Finset.sum_neg_distrib,sub_neg_eq_add]
    rw [show (∑ x, w x • (X^(r+n+x.1.val) * U i x.2)) = _ from (window p U v r n k i).symm,
      sub_add_sub_cancel',dvd_sub_comm,show r+n+k+1 = r+(n+(k+1)) by omega]
    exact cut_close ha _ _
  have hy := superpose T d (fun x => -w x) (by omega : r+n ≤ r+n+k+1)
    (by omega) hd hx z
  have h := X_pow_dvd_iff.mp hy (r+n+k) (Nat.lt_succ_self _)
  simp only [neg_smul,Finset.sum_neg_distrib,sub_neg_eq_add,map_add,map_sub,map_sum,
    coeff_smul,smul_eq_mul] at h
  rw [map_sub]
  have h' : coeff (r+n+k) (T.lift a z) - coeff (r+n+k) (T.lift b z) =
      ∑ x, w x * (coeff (r+n+k) (T.lift (d x) z) - coeff (r+n+k) (T.lift a z)) := by
    linear_combination -h
  rw [h',Fintype.sum_prod_type,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [w,d,Fin.val_zero,add_zero,delta,hN,map_sub]
  intro l _ hl0
  refine Finset.sum_eq_zero fun j _ => ?_
  have hl' : 0 < l.val := Fin.pos_iff_ne_zero.mpr hl0
  have hz := hl j (k-l.val) (by omega) (N+l.val) (by omega)
  rw [delta,show N+l.val+1+(k-l.val) = r+n+k by omega,map_sub] at hz
  exact mul_eq_zero_of_right _ hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Linear
end
