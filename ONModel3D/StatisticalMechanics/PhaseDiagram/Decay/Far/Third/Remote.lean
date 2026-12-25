module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Decay
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Exchange
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Reflected
public import Mathlib.Data.Nat.Log

/-! The far three-point function at single sites, twoplane/regular.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open MeasureTheory
open Duration (Window window unit window_unit)
open Growth (table labels triple envelope doubled)
open Ratio (echo sixfold)
open Radial (rad)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β ρ : ℝ}

theorem rad_eq_radius (x : Site) : rad x = radius x := by
  refine le_antisymm (Finset.sup_le fun k _ => Growth.coord_le x k) (Growth.radius_le_iff.mpr fun k => ?_)
  exact Finset.le_sup (f := fun k => (x k).natAbs) (Finset.mem_univ k)

theorem echo_pairing (z : Site) (k : Fin 3) (s : ℤ) :
    echo ν (pairing i j z) (.axis k) s = table i j ν {0, 0, (Normal.axis k).mirror s z}
      {z, (Normal.axis k).mirror s 0, (Normal.axis k).mirror s 0} := by
  rw [Growth.Chain.table_eq, echo]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [pairing, window_unit, Function.comp_apply, labels, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
    map_mul, map_pow, Complex.conj_conj]
  congr 1
  ring

/-- The mirror image of the near pair in one plane is far from it. -/
theorem image_distance (z : Site) (k : Fin 3) {s : ℤ} {D : ℕ} (hs : s.natAbs = 2 * D)
    (hD : 2 * radius z ≤ D) :
    radius ((Normal.axis k).mirror s z - (Normal.axis k).mirror s 0) = radius z ∧
      radius z ≤ radius ((Normal.axis k).mirror s 0) ∧
      radius z ≤ radius (z - (Normal.axis k).mirror s 0) ∧
      radius z ≤ radius ((Normal.axis k).mirror s z) ∧
      radius z ≤ radius (z - (Normal.axis k).mirror s z) := by
  have r1 := radius_image k s z
  have r2 : 2 * D ≤ radius ((Normal.axis k).mirror s 0) := by
    have h1 := Growth.coord_le ((Normal.axis k).mirror s 0) k
    have h2 : (Normal.axis k).mirror s 0 k = s := by rw [mirror_apply]; simp
    rwa [h2, hs] at h1
  generalize (Normal.axis k).mirror s 0 = o at *
  have h3 := Growth.radius_triangle o z 0
  have h4 := Growth.radius_triangle o ((Normal.axis k).mirror s z) 0
  rw [sub_zero, sub_zero, Growth.radius_comm o] at h3 h4
  exact ⟨r1, by omega, by omega, by omega, image_far k (by omega) le_rfl le_rfl⟩

/-- Two double labels, each with one ordinary label at the distance `t`. -/
theorem pair_table (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o z z' : Site) (t : ℕ), 1 ≤ t → t ≤ radius o → t ≤ radius z →
      t ≤ radius (z - o) → t ≤ radius z' → t ≤ radius (z' - o) → t ≤ radius (z - z') →
        table i j ν {0, 0, z'} {z, o, o} ≤ C * envelope i j ν ρ t ^ 2 * axial i j ν (t / 4) := by
  obtain ⟨C, hC, hs⟩ := Growth.separated (Product.exchange hij h) (Product.reflected hij h)
    (Growth.profile h hij) hρ 4
  refine ⟨C, hC, fun o z z' t ht h1 h2 h3 h4 h5 h6 => ?_⟩
  have h0 := hs (I := Bool) (O := Bool) (fun b => bif b then o else 0) (fun b => bif b then z else z')
    (fun _ => t) (fun _ => t) (fun _ => ht)
    (fun a b hab => le_max_of_le_right (by
      cases a <;> cases b <;> first | exact absurd rfl hab | simpa [Growth.radius_neg] using h1))
    (fun a b => le_max_of_le_right (by cases a <;> cases b <;> simpa))
    (fun b a => le_max_of_le_right (by cases a <;> cases b <;> simpa))
    (fun a b hab => le_max_of_le_right (by
      cases a <;> cases b <;> first
        | exact absurd rfl hab | simpa using h6 | simpa [Growth.radius_comm z' z] using h6))
    {false} {true} {false} {true} (by decide) (by decide) (by decide)
  have e1 : doubled (fun b => bif b then o else 0) (fun b => bif b then z else z')
      {false} {false} = {0, 0, z'} := by
    simp only [doubled, Finset.singleton_val, Multiset.map_singleton, Bool.cond_false]; rfl
  have e2 : doubled (fun b => bif b then o else 0) (fun b => bif b then z else z')
      {true} {true} = {z, o, o} := by
    simp only [doubled, Finset.singleton_val, Multiset.map_singleton, Bool.cond_true]
    rw [add_comm]; rfl
  have e3 : ({false} ∪ {true} : Finset Bool).card = 2 := by decide
  rw [e1, e2, Finset.prod_const, Finset.prod_const, e3,
    Real.sq_sqrt (Growth.axial_pos h hij (t / 4)).le] at h0
  exact h0

/-- The reflected squares of the near pair. -/
theorem pairing_square (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Site) (D : ℕ), 1 ≤ radius z → 2 * radius z ≤ D →
      sixfold ν (pairing i j z) D ≤
        C * D * envelope i j ν ρ (radius z) ^ 2 * axial i j ν (radius z / 4) := by
  obtain ⟨C, hC, hs⟩ := pair_table h hij hρ
  refine ⟨6 * C, by positivity, fun z D hz hD => ?_⟩
  set T := C * envelope i j ν ρ (radius z) ^ 2 * axial i j ν (radius z / 4)
  have hplane (k : Fin 3) (s : ℤ) (hs' : s.natAbs = 2 * D) :
      echo ν (pairing i j z) (.axis k) s ≤ T := by
    obtain ⟨r1, r2, r3, r4, r5⟩ := image_distance z k hs' hD
    rw [echo_pairing]
    exact hs _ _ _ _ hz r2 le_rfl r3 r4 r1.ge r5
  rw [sixfold]
  calc _ ≤ (D:ℝ) * ∑ _k : Fin 3, 2 * T := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (Nat.cast_nonneg D)
        rw [two_mul T]
        exact add_le_add (hplane k _ (by omega)) (hplane k _ (by omega))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [T]; push_cast; ring

/-- A far label costs the inverse distance, twoplane/regular.md (3). -/
theorem triple_far (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x z y : Site, 1 ≤ radius (z - x) → 16 * radius (z - x) ≤ radius (y - x) →
      triple i j ν x z y ≤ C * √(radius (z - x)) * envelope i j ν ρ (radius (z - x)) *
        √(axial i j ν (radius (z - x) / 4)) / radius (y - x) := by
  obtain ⟨C₁, hC₁, h1⟩ := signal_decay h hij
  obtain ⟨C₂, hC₂, h2⟩ := pairing_square h hij hρ
  refine ⟨2 * C₁ * √(8 * C₂), by positivity, fun x z y hz hy => ?_⟩
  rw [Growth.triple_translate h.stationary]
  generalize z - x = z at hz hy ⊢
  generalize y - x = y at hy ⊢
  set t := radius z with ht
  have hE := (Growth.profile h hij).envelope_pos (ρ := ρ) hz
  have hA := (Growth.axial_pos h hij (t / 4)).le
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, t ≤ 2 ^ m ∧ 2 ^ m ≤ 2 * t := by
    refine ⟨Nat.clog 2 t, Nat.le_pow_clog (by norm_num) t, ?_⟩
    rcases hz.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have h3 := Nat.pow_pred_clog_lt_self 2 h0
      have h4 : 0 < Nat.clog 2 t := Nat.clog_pos (by norm_num) h0
      have h5 : 2 ^ Nat.clog 2 t = 2 * 2 ^ (Nat.clog 2 t).pred := by
        rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h4]
      omega
  have h3 := h1 (pairing i j z) m (pairing_local hm1) y (by
    rw [rad_eq_radius, pow_add]; omega)
  have h4 := h2 z (2 ^ (m + 2)) hz (by rw [pow_add]; omega)
  have h5 : sixfold ν (pairing i j z) (2 ^ (m + 2)) ≤
      8 * C₂ * t * (envelope i j ν ρ t ^ 2 * axial i j ν (t / 4)) := by
    refine h4.trans ?_
    have h6 : ((2 ^ (m + 2) : ℕ) : ℝ) ≤ 8 * t := by
      have : 2 ^ (m + 2) ≤ 8 * t := by rw [pow_add]; omega
      exact_mod_cast this
    calc _ = C₂ * ((2 ^ (m + 2) : ℕ) : ℝ) * (envelope i j ν ρ t ^ 2 * axial i j ν (t / 4)) := by ring
      _ ≤ C₂ * (8 * t) * (envelope i j ν ρ t ^ 2 * axial i j ν (t / 4)) := by gcongr
      _ = _ := by ring
  have h7 : √(sixfold ν (pairing i j z) (2 ^ (m + 2))) ≤
      √(8 * C₂) * √t * (envelope i j ν ρ t * √(axial i j ν (t / 4))) := by
    refine (Real.sqrt_le_sqrt h5).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 8 * C₂ * t),
      Real.sqrt_mul (by positivity : (0:ℝ) ≤ 8 * C₂), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hE.le]
  refine (triple_le_signal h hij z y).trans ?_
  have h8 := (le_abs_self _).trans h3
  rw [rad_eq_radius] at h8
  calc _ ≤ 2 * (C₁ * √(sixfold ν (pairing i j z) (2 ^ (m + 2))) / radius y) :=
        mul_le_mul_of_nonneg_left h8 (by norm_num)
    _ ≤ 2 * (C₁ * (√(8 * C₂) * √t * (envelope i j ν ρ t * √(axial i j ν (t / 4)))) / radius y) := by
        gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
