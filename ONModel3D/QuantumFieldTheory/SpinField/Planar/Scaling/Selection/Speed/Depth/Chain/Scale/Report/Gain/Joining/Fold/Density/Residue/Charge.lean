module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Residue.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Residue.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Unchanged.Control
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the same radius moment and test precision for the full word and each of the three responses of an individual leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue

open Finset Filter Real WordJet PowerSeries Reference
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open UniqueCFT.Report (Law)
open Profile (Panel base unitSeries)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X]
    (T : Panel A) (q : Law (↥T.sites → A))
    (g : T.Test → X → Direction) (x : X) (h : T.Test →ₗ[ℝ] Direction)
    {Z B M H D E η : ℝ} {k r j d : ℕ}

open Unchanged (Bounded Covered)

variable {T q g x h}
variable (hh : Estimate q k r η h)
    (hz : Record T q Z) (hp : T.Positive q.mean) (hL : T.legs.card ≤ j)
    (hc : Covered T g q.mean x k r B E) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (he : 0 < E) (hZ : 1 ≤ Z) (hη : 0 ≤ η)
    (hr : ∀ i ∈ T.legs, (√(q.mean (T.pair i)))⁻¹ ≤ M)

local notation "Z₀" => 4*M^2*B^(j+1)
local notation "A₀" => fee k*(η*(Z^2*(E*Z₀)))

include hh hp hc hB hM he hZ hη

theorem response_term {Y a : T.Ω → T.Test} {v : T.Ω → Direction}
    (hy : Reporting q T.atoms (mass T q) Y)
    (ha : ∀ o ∈ T.atoms, ∀ y, |a o y| ≤ Z^2*Y o y)
    (hv : ∀ o ∈ T.atoms, ∀ H, Bounded T g x k B H o → testNorm k H⁻¹ (v o) ≤ Z₀) :
    testNorm k 1 (term T h v a) ≤ A₀ := by
  have hm := zero_lt_one.trans_le hM
  have hb := zero_lt_one.trans_le hB
  have hz := zero_lt_one.trans_le hZ
  exact hh.transfer hy hη (pow_pos hz 2) (by positivity)
    ha (Covered.moment T g q.mean x hc hp (by positivity) hv)

include hz hL

theorem whole : testNorm k 1 (term T h (full T g x) T.joint) ≤ A₀ :=
  response_term hh hp hc hB hM he hZ hη hz.joint (joint_bound T q hz hZ)
    (fun _ _ _ ht => full_le T g x hB hM hL ht)

include hr in
set_option maxHeartbeats 1600000 in
theorem single (i : T.I) (hi : i ∈ T.legs) :
    testNorm k 1 (term T h (point T q g x i) (marked T q i) -
      (term T h (edge T g x i) (marginal T q i) + term T h (pair T q g x i) (pairTest T q i))) ≤
        3*A₀ := by
  have h₁ := response_term (j := j) (v := point T q g x i) hh hp hc hB hM he hZ hη
    (hz.single i hi) (point_bound T q hz hZ i hi)
    (fun _ _ _ ht => point_le T q g x hB hM hL ht i hi (hr i hi))
  have h₂ := response_term (j := j) (v := edge T g x i) hh hp hc hB hM he hZ hη
    (hz.single i hi) (margin_bound T q hz hZ i hi)
    (fun _ _ _ ht => edge_le T g x hB hM hL ht i hi)
  have h₃ := response_term (j := j) (v := pair T q g x i) hh hp hc hB hM he hZ hη
    (prior T q hz hp) (pair_bound T q hz hp i hi)
    (fun _ _ _ ht => pair_le T q g x hB hL ht i hi (hp.pair i) (hr i hi))
  refine (map_sub_le_add ..).trans ((add_le_add h₁ ((map_add_le_add ..).trans
    (add_le_add h₂ h₃))).trans_eq ?_)
  ring

include hr in
theorem charge (hu : base ∘ g = q.mean) :
    testNorm k 1 (pulse T g x h) ≤ (1+3*(j:ℝ))*A₀ := by
  rw [expand T q g x h hu hp]
  have h₁ := whole hh hz hp hL hc hB hM he hZ hη
  have h₂ := single hh hz hp hL hc hB hM he hZ hη hr
  refine (map_add_le_add ..).trans ((add_le_add h₁ ((map_sum_le_sum ..).trans (sum_le_sum h₂))).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have h₀ := fee_nonneg k
  have hm := zero_lt_one.trans_le hM
  have hb := zero_lt_one.trans_le hB
  have h' : 0 ≤ A₀ := by positivity
  linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hL) h']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue
end
