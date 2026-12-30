module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment.Array

/-! The high tail contributes only the diagonal order to each sparse average, uniformly over nearby centers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Detect
open Detect (gibbsAverage freeCube prediction)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd (sparse sparse_apply count count_pos count_one
  count_eq reach cell cell_inside cell_separated)
open Stress.Fixed.Construction.Displacement.Posterior (Local)
open Detect.Displacement.Posterior (normMoment normMoment_nonneg Costs)
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift shift_zero shift_sub)

variable {β C A H T : ℝ} {d r s p b : ℕ} {X : Observable}

private theorem pointwise (d r p : ℕ) (X : Observable) (hT : 0 < T)
    (x : Site) (σ : SpinConfiguration 2) :
    |shift x (sparse d r (tail T X)) σ|^p ≤
      (count d)⁻¹^p * (singles d p (fun u => x + cell r u) X σ +
        ((count d)^p/T^p)*doubles d p (fun u => x + cell r u) X σ) := by
  change |sparse d r (tail T X) (QFTInfra.LatticeMaximalCorrelation.translate x σ)|^p ≤ _
  rw [sparse_apply,abs_mul,abs_of_pos (inv_pos.mpr (count_pos d)),mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr (count_pos d).le) p)
  have he (u : Site) : shift (cell r u) (tail T X) (QFTInfra.LatticeMaximalCorrelation.translate x σ) =
      shift (x + cell r u) (tail T X) σ :=
    congrFun (shift_shift ..) _
  simp_rw [he]
  exact active_power p (box d) ⟨0,Stress.Fixed.Construction.Displacement.origin_mem d⟩
    (fun u => shift (x + cell r u) X σ) (fun u => shift (x + cell r u) (tail T X) σ)
    hT (fun _ => tail_abs hT.le X _) (fun _ => active_tail hT.le)

private theorem algebra {n : ℝ} (hn : 1 ≤ n) (hH : 0 < H) (C : ℝ) (p : ℕ) :
    n⁻¹^(p+1) * (n * (C * H^(p+1)) +
      (n^(p+1)/(n^2*H)^(p+1))*(n^2*(C^2*(H^(p+1))^2))) ≤
        (C+C^2) / n^p * H^(p+1) := by
  have hn' := zero_lt_one.trans_le hn
  calc
    _ = (C / n^p + C^2 / (n^p)^2) * H^(p+1) := by
      rw [inv_pow,mul_pow,show (n^2)^(p+1) = (n^(p+1))^2 by rw [← pow_mul,← pow_mul,Nat.mul_comm]]
      rw [pow_succ n]
      field_simp
    _ ≤ (C / n^p + C^2 / n^p) * H^(p+1) := by
      refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (by positivity)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (le_self_pow₀ (one_le_pow₀ hn) (by decide))
    _ = _ := by rw [add_div]

theorem sparse_bound [Coupling β] (h : Costs β b C A) (hr : b ≤ r) (hs : 2*r ≤ s)
    (hX : Continuous X) (hd : DependsOn X (box r : Set Site))
    (hH : 0 < H) (hm : normMoment β r (p+1) X ≤ H^(p+1))
    {t : ℕ} (ht : t + reach d r ≤ s) (x : Site) (hx : x ∈ box t) :
    normMoment β s (p+1) (shift x (sparse d r (tail ((count d)^2*H) X))) ≤
      (C+C^2) / (count d)^p * H^(p+1) := by
  let μ := freeCube β s
  let z : Site → Site := fun u => x + cell r u
  let N := count d
  let T := N^2 * H
  have hN : 0 < N := count_pos d
  have hT : 0 < T := by unfold T; positivity
  have hi := singles_int μ d (p+1) z hX
  have hj := doubles_int μ d (p+1) z hX
  have hY := shift_continuous x (average_continuous d r (tail_continuous T hX))
  have hu := integral_mono ((IsBoundedObservable.of_continuous (hY.abs.pow (p+1))).integrable μ)
    ((hi.add (hj.const_mul (N^(p+1)/T^(p+1)))).const_mul (N⁻¹^(p+1))) (pointwise d r (p+1) X hT x)
  rw [integral_const_mul,integral_add' hi (hj.const_mul _),integral_const_mul] at hu
  have hz (u) (hu : u ∈ box d) : z u ∈ box s :=
    Cut.box_subset ht (Stress.Fixed.Construction.Displacement.add_mem hx (cell_inside r hu))
  have hv (u v : Site) (huv : u ≠ v) : 16*(r:ℝ) < dist (z u) (z v) := by
    have hr' := h.lower.trans hr
    rw [show z u = x + cell r u from rfl,show z v = x + cell r v from rfl,dist_add_left]
    exact lt_of_le_of_lt (by exact_mod_cast (by omega : 16*r ≤ 16*(2*r)))
      (cell_separated (by omega) huv)
  refine hu.trans (le_trans ?_ (algebra (count_one d) hH C p))
  exact mul_le_mul_of_nonneg_left (add_le_add (singles_bound h hr hs hz hX hd hm)
    (mul_le_mul_of_nonneg_left (doubles_bound h hr hs hz hv hX hd hm) (by positivity)))
    (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment
