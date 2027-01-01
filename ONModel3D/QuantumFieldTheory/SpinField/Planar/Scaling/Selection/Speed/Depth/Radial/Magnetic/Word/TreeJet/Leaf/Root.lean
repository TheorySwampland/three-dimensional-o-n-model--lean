module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Quotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At the chosen test radius the reference root is close to one before multiplication by its scalar inverse. The multiplicative loss is uniform in the order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j : ℕ} {a D : ℝ} {v : Direction}

def rootRate (k : ℕ) (a : ℝ) := a/((k:ℝ)+1)/(2*((k:ℝ)+1))

theorem rootRate_pos (k : ℕ) (ha : 0 < a) : 0 < rootRate k a := by
  unfold rootRate
  positivity

theorem inverse_root (k : ℕ) (ha : 0 < a) (hD : 1 ≤ D) :
    ∀ᶠ j : ℕ in atTop, ∀ v : Direction, coeff 0 v = 1 →
      testNorm k 1 v ≤ D*exp (rootRate k a*j) →
        testNorm k (Arm.test a k j) (referenceRoot v)⁻¹ ≤ 2 := by
  let t := a/((k:ℝ)+1)
  have ht : 0 < t := by unfold t; positivity
  let H := (Profile.rootCost k * D)^(k+1)
  filter_upwards [absorb (half_pos ht) (2*H)] with j hj v hv hp
  let r := Arm.test a k j
  have hr : 0 ≤ r := (exp_pos _).le
  have hu : r ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (Nat.cast_nonneg _))
  have h₁ := Profile.root_bound k v hv (one_le_mul_of_one_le_of_one_le hD
    (one_le_exp_iff.mpr (mul_nonneg (rootRate_pos k ha).le (Nat.cast_nonneg _)))) hp
  have h₂ : testNorm k r (1-referenceRoot v) ≤ 1/2 := by
    have h := test_positive hr hu k (referenceRoot v)
    rw [referenceRoot_unit hv,map_one] at h
    rw [← neg_sub,map_neg_eq_map]
    refine h.trans ((mul_le_mul_of_nonneg_left h₁ hr).trans ?_)
    rw [← mul_assoc (Profile.rootCost k),mul_pow,← exp_natCast_mul]
    have hx : ((k+1:ℕ):ℝ)*(rootRate k a*j) = t/2*j := by
      rw [Nat.cast_add,Nat.cast_one]
      unfold rootRate t
      field_simp
    rw [hx,mul_left_comm,show r = exp (-t*j) from rfl,← exp_add,
      show -t*j+t/2*j = -(t/2*j) by ring,exp_neg]
    change H*(exp (t/2*j))⁻¹ ≤ 1/2
    rw [← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [hj]
  have hh := cancel_near_one h₂ (referenceRoot v)⁻¹
  have hb : constantCoeff (referenceRoot v) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,referenceRoot_unit hv]
    exact one_ne_zero
  rwa [PowerSeries.mul_inv_cancel _ hb,test_one,mul_one] at hh

open Critical Reference
open Survey (Index)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Profile (base unitSeries)

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : ℕ} {K : Channel (width b) A} {Y : Signal.Mark → ℕ × Finset Site}
    {m : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X} {s : ℕ} {n : ℤ} {x : X}
    {w : List Signal.Mark} {q : Letters A}
local notation "G" => Profile.test U s n

theorem normalizer_bound (hc : Consistent U s n)
    {d : ℕ} (hd : d ≠ 0)
    (hp : Survey.Paid K Y m w U s n q x (k+1) d (D*exp (rootRate k a*j)))
    (h : ∀ v : Direction, coeff 0 v = 1 → testNorm k 1 v ≤ D*exp (rootRate k a*j) →
      testNorm k (Arm.test a k j) (referenceRoot v)⁻¹ ≤ 2)
    (i : Index w) :
    testNorm k (Arm.test a k j) (normalizer K Y m U s n x (w.get i)) ≤
      2*(√(base (G (pair K Y m (w.get i)))))⁻¹ := by
  have hh := h _ (Profile.unit_zero (Profile.test_graded U s n _) x)
    (pair_cost K Y m x w hc hp hd i)
  rw [normalizer,mul_comm,test_scale,abs_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _)),mul_comm]
  exact mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr (sqrt_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end
