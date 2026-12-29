module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Uniform.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Block.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Ratio
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pairwise digit comparisons bound the squared error of projecting the full
vacuum onto the uniform vector in a selected finite set of digits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Matrix MeasureTheory UniqueCFT.Entropy Loop.Time.Light
open Plane.Bridge (Config)
open scoped Kronecker

local notation "Pattern" => UniqueCFT.Entropy.Pattern

private theorem variance_le {I : Type*} [Fintype I] [Nonempty I] {d : ℝ}
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hr : ∀ i j, p i ≤ Real.exp (2*d) * p j) :
    (∑ i, (Real.sqrt (p i) - (∑ j, Real.sqrt (p j)) / Fintype.card I)^2) ≤
      2*d^2 * ∑ i, p i := by
  let c : ℝ := Fintype.card I
  have hc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  have hpair (i j : I) :
      (Real.sqrt (p i) - Real.sqrt (p j))^2 ≤ d^2 * (p i + p j) := by
    nlinarith only [Plane.Bit.deficit (hp i) (hp j) (hr i j) (hr j i),
      Real.sq_sqrt (hp i), Real.sq_sqrt (hp j)]
  have havg (i : I) : Real.sqrt (p i) - (∑ j, Real.sqrt (p j)) / c =
      (∑ j, (Real.sqrt (p i) - Real.sqrt (p j))) / c := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
    change _ = (c * Real.sqrt (p i) - _) / c
    field_simp
  calc
    _ ≤ ∑ i, (∑ j, (Real.sqrt (p i) - Real.sqrt (p j))^2) / c := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [show (Fintype.card I : ℝ) = c from rfl,havg]
      simpa only [Finset.card_univ,c] using
        (sum_div_card_sq_le_sum_sq_div_card (s := Finset.univ)
          (f := fun j => Real.sqrt (p i) - Real.sqrt (p j)))
    _ ≤ ∑ i, (∑ j, d^2 * (p i + p j)) / c :=
      Finset.sum_le_sum fun i _ =>
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hpair i j) hc.le
    _ = _ := by
      simp only [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
      change d^2 * (c * (∑ i, p i) + c * (∑ i, p i)) / c = _
      field_simp
      ring

theorem vacuumAt_uniformOnRegion_sq (ν : ProbabilityMeasure Config) {F D : Finset Plane.Bit}
    (hF : F ⊆ D) (d : Plane.Bit → ℝ) (hd : ∀ i ∈ F, 0 ≤ d i)
    (hp : ∀ i ∈ F, Plane.Bit.Pair (Plane.data ν) i (d i)) :
    ‖vacuumAt ν D - uniformOnRegion hF (vacuumAt ν D)‖ ^ 2 ≤
      2 * (∑ i ∈ F, d i)^2 := by
  let μ := Plane.data ν
  let δ := ∑ i ∈ F, d i
  let e := Mutual.subsetSplit hF
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm
  let p (x : Pattern F) (z : Pattern (D \ F)) := UniqueCFT.Entropy.weight μ (e.symm (x,z))
  let M : Matrix (Pattern F) (Pattern (D \ F)) ℂ := .of fun x z => (Real.sqrt (p x z) : ℂ)
  let v := Wave.embed M
  have hv : E v = vacuumAt ν D := by
    ext w
    change (Real.sqrt (p (e w).1 (e w).2) : ℂ) =
      (Real.sqrt (UniqueCFT.Entropy.weight μ w) : ℂ)
    simp only [p,Prod.eta,e.symm_apply_apply]
  have hP : E.conjStarAlgEquiv (Wave.rows (Pattern (D \ F)) (uniformProject (Pattern F))) =
      uniformOnRegion hF := Wave.conjugate_reindex e _
  have happ (x : Pattern F) (z : Pattern (D \ F)) :
      (uniformProject (Pattern F) * M) x z =
        Complex.ofReal ((∑ y, Real.sqrt (p y z)) / (Fintype.card (Pattern F) : ℝ)) := by
    change (uniformProject (Pattern F) *ᵥ (fun y => (Real.sqrt (p y z) : ℂ))) x = _
    simp only [uniformProject_mulVec,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
  have hr (z : Pattern (D \ F)) (x y : Pattern F) :
      p x z ≤ Real.exp (2*δ) * p y z := by
    exact Channel.Tail.pattern_ratio hF d hd hp (e.symm (x,z)) (e.symm (y,z)) fun j hj => by
      simp [e,Mutual.subsetSplit,split,hj]
  have ht : (∑ z, ∑ x, p x z) = 1 := by
    exact (Fintype.sum_prod_type_right
      (fun w => UniqueCFT.Entropy.weight μ (e.symm w))).symm.trans
      ((e.symm.sum_comp (UniqueCFT.Entropy.weight μ)).trans (sum_weight μ D))
  rw [← hv,← hP,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,E.symm_apply_apply,
    ← map_sub,E.norm_map,Wave.rows_embed,EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type_right,PiLp.sub_apply,v,Wave.embed,happ,M,Matrix.of_apply,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  calc
    _ ≤ ∑ z, 2 * δ^2 * ∑ x, p x z :=
      Finset.sum_le_sum fun z _ => variance_le (fun x => p x z) (fun x => weight_nonneg μ _) (hr z)
    _ = _ := by rw [← Finset.mul_sum,ht,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
