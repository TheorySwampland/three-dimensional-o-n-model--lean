module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin.Limit

/-! A slot replaced by an external point has distance weight one.
This saves one positive power of the minimum distance compared with
the fully local word, irrespective of the orientation of the slot. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin

open Critical Heat Filter NonGaussian Finset Set
open QFTInfra.Foundation (Config Point)

variable {n : ℕ} {X : Config 2 n} {z : Point 2} {d Δ C : ℝ}

theorem replaced_distances (hd : d ∈ Ioc (0:ℝ) 1)
    (hsep : ∀ i j, i ≠ j → d ≤ dist (X i) (X j))
    (hz : ∀ j, 1 ≤ dist (X j) z) (i : Fin n) :
    Component.Distances (Function.update X i z) (fun j => if j = i then 1 else d) := by
  refine ⟨fun j => ?_,fun j k hjk => ?_⟩
  · split
    · exact ⟨zero_lt_one,le_rfl⟩
    exact hd
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl,Function.update_self,Function.update_of_ne hjk.symm,dist_comm]
    exact hz k
  rw [ite_eq_right hj,Function.update_of_ne hj]
  by_cases hk : k = i
  · subst k
    rw [Function.update_self]
    exact hd.2.trans (hz j)
  rw [Function.update_of_ne hk]
  exact hsep j k hjk

theorem replaced_product (hd : 0 < d) (i : Fin n) (Δ : ℝ) :
    d ^ (Δ*n) = d ^ Δ * ∏ j : Fin n, (if j = i then 1 else d) ^ Δ := by
  rw [Real.rpow_mul_natCast hd.le,← Fin.prod_const,
    ← mul_prod_erase _ (fun _ => d ^ Δ) (mem_univ i),
    ← mul_prod_erase _ (fun j => (if j = i then 1 else d) ^ Δ) (mem_univ i),
    ite_eq_left rfl, Real.one_rpow, one_mul]
  apply congrArg (d ^ Δ * ·)
  exact prod_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1]

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {T : ℕ → ℝ} {t : ℝ} {P Q : FieldLaw 2}

theorem replaced_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t u Q P)
    (hT : Tendsto T atTop atTop) (ht : 0 ≤ t) (hC : 0 ≤ C) (hc : PairCost P Δ C)
    (l : Fin n → Bool) (hd : d ∈ Ioc (0:ℝ) 1)
    (hsep : ∀ i j, i ≠ j → d ≤ dist (X i) (X j))
    (hz : ∀ j, 1 ≤ dist (X j) z) (i : Fin n) :
    d ^ (Δ*n) * Sign.cosine P l (Function.update X i z) ≤
      d ^ Δ * (2^n * Component.wickCost n C) := by
  have hw := replaced_distances hd hsep hz i
  have hh := (Sign.expansion P Δ l _ _ hw).bound hν hS hp h hT ht hC hc
  rw [replaced_product hd.1 i Δ,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) (Real.rpow_nonneg hd.1.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin
