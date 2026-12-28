module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Terminal.Response
import Mathlib.Tactic.Ring

/-! First variations of the controlled lift on finite jets. The
quadratic error is divisible by the square of the initial order.
The Euler operator preserves this filtration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Linear

open PowerSeries Selection.Terminal

variable {ι α : Type} [Fintype ι] (T : Observation ι α)

def E : Series →ₗ[ℂ] Series := (X : Series) • (derivative (R := ℂ)).toLinearMap

theorem E_apply (x : Series) : E x = X * derivative x := rfl

theorem E_dvd {n : ℕ} {x : Series} (h : X^n ∣ x) : X^n ∣ E x := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [E_apply,coeff_euler,X_pow_dvd_iff.mp h k hk,mul_zero]

abbrev Variation (ι α : Type) := (α → Series) × (ι → Series)

def variation (a b : Arc ι) : Variation ι α :=
  (fun z => T.lift b z - T.lift a z,fun i => b (MvPowerSeries.X i) - a (MvPowerSeries.X i))

def error (a : Arc ι) (z : α) : Variation ι α →ₗ[ℂ] Series where
  toFun v := E (v.1 z) - ∑ i, (v.1 (T.shift z i) * E (a (MvPowerSeries.X i)) +
    T.lift a (T.shift z i) * E (v.2 i))
  map_add' u v := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,add_mul,mul_add]
    rw [sub_add_sub_comm]
    congr 1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => add_add_add_comm _ _ _ _
  map_smul' c v := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,RingHom.id_apply,
      smul_sub,Finset.smul_sum,smul_add,smul_mul_assoc,mul_smul_comm]

variable {T} {q m : ℕ} {a b : Arc ι}

theorem estimate {v : Variation ι α} (hy : ∀ z, constantCoeff (v.1 z) = 0)
    (hx : ∀ i, X^m ∣ v.2 i) (he : ∀ z, X^m ∣ error T a z v) (z : α) :
    X^m ∣ v.1 z := by
  have hd (n) (hn : n ≤ m) (w : α) : X^n ∣ v.1 w := by
    induction n generalizing w with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      have h : X^(n+1) ∣ E (v.1 w) := by
        apply (dvd_sub_left _).mp ((pow_dvd_pow _ hn).trans (he w))
        refine Finset.dvd_sum fun i _ => dvd_add ?_ ?_
        · rw [pow_succ]
          exact mul_dvd_mul (ih (Nat.le_of_succ_le hn) _) (dvd_mul_right X _)
        exact dvd_mul_of_dvd_right ((pow_dvd_pow _ hn).trans (E_dvd (hx i))) _
      apply X_pow_dvd_iff.mpr
      intro k hk
      by_cases hk0 : k = 0
      · rw [hk0,coeff_zero_eq_constantCoeff_apply,hy]
      have hh := X_pow_dvd_iff.mp h k hk
      rw [E_apply,coeff_euler] at hh
      exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr hk0)
  exact hd m le_rfl z

theorem variation_error (a b : Arc ι) (z : α) :
    error T a z (variation T a b) =
      ∑ i, (variation T a b).1 (T.shift z i) * E ((variation T a b).2 i) := by
  have hd (c : Arc ι) : E (T.lift c z) =
      ∑ i, T.lift c (T.shift z i) * E (c (MvPowerSeries.X i)) := by
    rw [E_apply,(T.controlled c).2,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  change E (T.lift b z - T.lift a z) - _ = _
  rw [map_sub,hd,hd,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [variation,map_sub]
  ring

theorem variation_close (T : Observation ι α)
    (h : ∀ i, X^q ∣ b (MvPowerSeries.X i) - a (MvPowerSeries.X i)) (z : α) :
    X^q ∣ T.lift b z - T.lift a z := by
  refine estimate (T := T) (a := a) (v := variation T a b) ?_ h ?_ z
  · intro w
    rw [variation,map_sub,(T.controlled b).1,(T.controlled a).1,sub_self]
  intro w
  rw [variation_error]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (E_dvd (h i)) _

theorem quadratic_error (T : Observation ι α) (hm : m ≤ q+q)
    (h : ∀ i, X^q ∣ b (MvPowerSeries.X i) - a (MvPowerSeries.X i)) (z : α) :
    X^m ∣ error T a z (variation T a b) := by
  rw [variation_error]
  refine (pow_dvd_pow _ hm).trans ?_
  rw [pow_add]
  exact Finset.dvd_sum fun i _ => mul_dvd_mul (variation_close T h _) (E_dvd (h i))

theorem superpose (T : Observation ι α) {β : Type} [Fintype β]
    (c : β → Arc ι) (ξ : β → ℂ) (hm : q ≤ m) (hh : m ≤ q+q)
    (h : ∀ j i, X^q ∣ c j (MvPowerSeries.X i) - a (MvPowerSeries.X i))
    (hx : ∀ i, X^m ∣ b (MvPowerSeries.X i) - a (MvPowerSeries.X i) -
      ∑ j, ξ j • (c j (MvPowerSeries.X i) - a (MvPowerSeries.X i))) (z : α) :
    X^m ∣ T.lift b z - T.lift a z - ∑ j, ξ j • (T.lift (c j) z - T.lift a z) := by
  let v := variation T a b - ∑ j, ξ j • variation T a (c j)
  have hb (i) : X^q ∣ b (MvPowerSeries.X i) - a (MvPowerSeries.X i) := by
    refine (dvd_sub_left ?_).mp ((pow_dvd_pow _ hm).trans (hx i))
    refine Finset.dvd_sum fun j _ => ?_
    rw [smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (h j i) _
  have he (w) : X^m ∣ error T a w v := by
    unfold v
    rw [map_sub,map_sum]
    refine dvd_sub (quadratic_error T hh hb w) (Finset.dvd_sum fun j _ => ?_)
    rw [map_smul,smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (quadratic_error T hh (h j) w) _
  have vy (w) : v.1 w =
      T.lift b w - T.lift a w - ∑ j, ξ j • (T.lift (c j) w - T.lift a w) := by
    simp only [v,Prod.fst_sub,Prod.fst_sum,Pi.sub_apply,Finset.sum_apply,Prod.smul_fst,
      Pi.smul_apply,variation]
  rw [← vy]
  refine estimate ?_ ?_ he z
  · intro w
    rw [vy,map_sub,map_sub,(T.controlled b).1,(T.controlled a).1,sub_self,map_sum]
    simp only [constantCoeff_smul,map_sub,(T.controlled _).1,sub_self,smul_zero,
      Finset.sum_const_zero]
  intro i
  simpa only [v,Prod.snd_sub,Prod.snd_sum,Pi.sub_apply,Finset.sum_apply,Prod.smul_snd,
    Pi.smul_apply,variation] using hx i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Linear
end
