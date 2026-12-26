module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Twin.Basic

/-! Each row at a site of the doubled layer has one contribution from
its own side and one across the plane. Reflection transports the first
bound, and the total cost at this level controls the second. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open NonGaussian
open Free (Dose edge mirrorDose mirrorDose_apply mirrorDose_support)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {ν : State}

theorem mirror_sum (i : Fin 3) (k : ℤ) (v : Dose) (A B : ℝ) :
    (∑ y ∈ (mirrorDose i k v).support, mirrorDose i k v y * A * B) =
      ∑ y ∈ v.support, v y * A * B := by
  have hi : Function.Involutive (axisReflection i k) := fun _ => by simp [axisReflection]
  rw [mirrorDose_support, Finset.sum_image hi.injective.injOn]
  exact Finset.sum_congr rfl fun y _ => by rw [mirrorDose_apply, hi y]

theorem mirror_row (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3) (k : ℤ) (v : Dose) (x : Site) :
    (∑ y ∈ (mirrorDose i k v).support, edge ν x y * mirrorDose i k v y) =
      ∑ y ∈ v.support, edge ν (axisReflection i k x) y * v y := by
  have hi : Function.Involutive (axisReflection i k) := fun _ => by simp [axisReflection]
  rw [mirrorDose_support, Finset.sum_image hi.injective.injOn]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mirrorDose_apply, hi y, ← edge_mirror hν i k (axisReflection i k x) y, hi x]

private theorem sum_add (v w : Dose) (A B : ℝ) :
    (∑ y ∈ (v + w).support, (v + w) y * A * B) =
      (∑ y ∈ v.support, v y * A * B) + ∑ y ∈ w.support, w y * A * B :=
  Finsupp.sum_add_index' (f := v) (g := w) (h := fun _ c => c * A * B)
    (fun _ => by simp) (fun _ _ _ => by simp only [add_mul])

private theorem row_add (ν : State) (v w : Dose) (x : Site) :
    (∑ y ∈ (v + w).support, edge ν x y * (v + w) y) =
      (∑ y ∈ v.support, edge ν x y * v y) + ∑ y ∈ w.support, edge ν x y * w y :=
  Finsupp.sum_add_index' (f := v) (g := w) (h := fun y c => edge ν x y * c)
    (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

variable {K : Type} [Fintype K] [LinearOrder K] {i : Fin 3} {k : ℤ}
    {f : K → Dose} {A T η : ℝ} {B m : K → ℝ}

theorem Ordered.across_row (hp : Ordered ν f A B m T η) (ha : Across ν i k f A B)
    (j : K) (x : Site) (hx : f j (axisReflection i k x) ≠ 0) :
    ∑ y ∈ (f j).support, edge ν x y * f j y ≤ m j := by
  refine le_trans (Finset.sum_le_sum ?_) (hp.total j)
  intro y hy
  have h := ha.apart j j (axisReflection i k x) y hx (Finsupp.mem_support_iff.mp hy)
  rw [show axisReflection i k (axisReflection i k x) = x by simp [axisReflection]] at h
  have he := h.trans (div_le_self (mul_pos hp.ha (hp.hb j)).le (by norm_num))
  exact (mul_le_mul_of_nonneg_right he (hp.pos j y)).trans_eq (by ac_rfl)

theorem Ordered.twin_sum (hp : Ordered ν f A B m T η) (_hν : IsFreeBoundaryState betaChi ν)
    (_ha : Across ν i k f A B) (j : K) :
    ∑ x ∈ (twin i k f j).support, twin i k f j x * A * B j ≤ twice m j := by
  rw [twin, sum_add, mirror_sum, twice, two_mul]
  exact add_le_add (hp.total j) (hp.total j)

theorem Ordered.twin_row (hp : Ordered ν f A B m T η) (hν : IsFreeBoundaryState betaChi ν)
    (ha : Across ν i k f A B) (j : K) (x : Site) (hx : twin i k f j x ≠ 0) :
    ∑ y ∈ (twin i k f j).support, edge ν x y * twin i k f j y ≤ twice m j := by
  rw [twin, row_add, mirror_row hν, twice, two_mul]
  rcases (twin_ne_iff hp.pos i k j x).mp hx with hx | hx
  · exact add_le_add (hp.row j _ hx) (hp.across_row ha j x hx)
  · exact add_le_add (hp.across_row ha j _ (by simpa [axisReflection] using hx)) (hp.row j x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer
