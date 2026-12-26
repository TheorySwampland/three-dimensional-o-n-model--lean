module

public import ONModel3D.StatisticalMechanics.Cylinder.Direction.Cap
public import ONModel3D.StatisticalMechanics.Cylinder.Frame.Action
public import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! Partition of the spin sphere into unit bands after rescaling
the distance to the north pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Damping

open Direction MeasureTheory

variable {N : ℕ+} {R t : ℝ}

theorem invariant (N : ℕ+) :
    Invariant (sphereLaw N) (fun x : Spin N => x.val) :=
  fun g => ⟨Frame.act g,Frame.act_preserving g,Frame.act_val g⟩

theorem cap (N : ℕ+) (ht : 0 < t) :
    (sphereLaw N).real {x : Spin N | ‖x.val - (north N).val‖ ≤ t} ≤
      2^N.val * t^(N.val-1) := by
  have h := (invariant N).cap measurable_subtypeVal (show (0:ℝ) < 1 by norm_num)
    (north N).val ht
  simpa only [norm_eq_of_mem_sphere,le_refl,true_and,one_pow,div_one] using h

def radius (R : ℝ) (x : Spin N) : ℝ := R * ‖x.val - (north N).val‖

theorem radius_nonneg (hR : 0 < R) (x : Spin N) : 0 ≤ radius R x :=
  mul_nonneg hR.le (norm_nonneg _)

theorem continuous_radius (N : ℕ+) (R : ℝ) : Continuous (radius (N := N) R) :=
  continuous_const.mul (continuous_subtypeVal.sub continuous_const).norm

def band (N : ℕ+) (R : ℝ) (n : ℕ) : Set (Spin N) :=
  {x | ⌊radius R x⌋₊ = n}

theorem measurable_band (N : ℕ+) (R : ℝ) (n : ℕ) : MeasurableSet (band N R n) :=
  (continuous_radius N R).measurable.nat_floor (measurableSet_singleton n)

theorem band_sum (R : ℝ) {f : Spin N → ℝ} (hf : Integrable f (sphereLaw N)) :
    HasSum (fun n => ∫ x in band N R n, f x ∂sphereLaw N)
      (∫ x, f x ∂sphereLaw N) := by
  have hd : Pairwise (Function.onFun Disjoint (band N R)) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hx hy =>
      h (Eq.trans (Eq.symm hx) hy)
  have hu : (⋃ n, band N R n) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨⌊radius R x⌋₊,rfl⟩
  simpa only [hu,setIntegral_univ] using
    hasSum_integral_iUnion (measurable_band N R) hd hf.integrableOn

theorem band_le (N : ℕ+) (hR : 0 < R) (n : ℕ) :
    R^(N.val-1) * (sphereLaw N).real (band N R n) ≤
      2^N.val * ((n:ℝ)+1)^(N.val-1) := by
  have hs : band N R n ⊆ {x : Spin N | ‖x.val - (north N).val‖ ≤ ((n:ℝ)+1)/R} := by
    intro x hx
    have hn := Nat.lt_floor_add_one (radius R x)
    rw [show ⌊radius R x⌋₊ = n from hx] at hn
    exact (le_div_iff₀ hR).mpr ((mul_comm _ R).le.trans hn.le)
  have ht : 0 < ((n:ℝ)+1)/R := by positivity
  refine (mul_le_mul_of_nonneg_left ((measureReal_mono hs).trans (cap N ht))
    (pow_nonneg hR.le _)).trans_eq ?_
  rw [div_pow,mul_comm (R^_),mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Damping
end
