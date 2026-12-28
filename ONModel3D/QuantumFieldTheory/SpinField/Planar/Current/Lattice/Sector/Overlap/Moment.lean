module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge

/-!
# Uniform moments of the smeared overlap

The bound holds in the infinite free state and in every finite free volume
which contains the pairs, because moments of one component grow with the
volume.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap

open Critical NonGaussian Scaling MeasureTheory Filter
open Critical.Interaction hiding radius
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Report.White (bubble_le outside floor_geometry)
open Stress.Fixed.Construction.Displacement.Report.White.Price
open QFTInfra.Field.CorrelationFunction
open Threshold (boxSum_pos twoPoint_nonneg)
open StatisticalMechanics (volumeLaw)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M' : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K' : Kernel 2} {Δ : ℝ} {K r ρ : ℕ} {c : Site}

/-- The magnetic unit at a fixed multiple of the resolution. -/
theorem unit_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M' W K' Δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ r : ℕ in atTop, ∀ R : ℕ, r ≤ R →
      (z (mesh r)).val ^ 2 * (boxSum ν R / (R : ℝ) ^ 3) ≤ L := by
  obtain ⟨L, hL, hl⟩ := Stress.Fixed.Gap.Pressure.box_upper hν hS h
  have hs := slidingConstant_pos
  refine ⟨L * slidingConstant, by positivity, ?_⟩
  filter_upwards [hl, eventually_gt_atTop 0] with r hr hr₀ R hR
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr₀
  have hR' : (r : ℝ) ≤ R := by exact_mod_cast hR
  have hR₀ : (0 : ℝ) < R := hr'.trans_le hR'
  have hb := boxSum_pos hν r
  have hh := Threshold.boxSum_scale hν hr₀ hR
  have he : boxSum ν R / (R : ℝ) ^ 3 = boxSum ν R / (R : ℝ) ^ 2 / R := by field_simp
  calc
    _ ≤ (z (mesh r)).val ^ 2 * (slidingConstant * (boxSum ν r / (r : ℝ) ^ 2) / r) := by
      rw [he]
      gcongr
    _ = slidingConstant * ((z (mesh r)).val ^ 2 * boxSum ν r) / (r : ℝ) ^ 3 := by field_simp
    _ ≤ slidingConstant * (L * (r : ℝ) ^ 3) / (r : ℝ) ^ 3 := by gcongr
    _ = _ := by field_simp

theorem card_box_ge (ρ : ℕ) : (ρ : ℝ) ^ 3 ≤ (box ρ).card := by
  have h := Critical.succ_cube_le_card_box ρ
  exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ ρ) 3).trans h

theorem card_box_pos (ρ : ℕ) : (0 : ℝ) < (box ρ).card := by
  exact_mod_cast Finset.card_pos.mpr ⟨0, WallGate.origin_mem ρ⟩

theorem wick_le (hν : IsFreeBoundaryState betaChi ν) {a : ℝ} (ha : 0 ≤ a) (i b d : Fin 2)
    (v w : ↥(box ρ)) :
    0 ≤ Reflection.wick (fun b (v : ↥(box ρ)) => place c b v.val) (fun _ => i) ν a b d v w ∧
    Reflection.wick (fun b (v : ↥(box ρ)) => place c b v.val) (fun _ => i) ν a b d v w ≤
      a * twoPoint ν (place c d w.val - place c b v.val) := by
  have hp := twoPoint_nonneg hν (place c d w.val - place c b v.val)
  unfold Reflection.wick
  rw [ite_eq_left rfl]
  exact ⟨by positivity, mul_le_mul_of_nonneg_left (half_le_self hp) ha⟩

theorem energy (hν : IsFreeBoundaryState betaChi ν) (hp : Placed K r ρ c) {a : ℝ} (ha : 0 ≤ a)
    (i b d : Fin 2) :
    (∑ v, ∑ w, Reflection.wick (fun b (v : ↥(box ρ)) => place c b v.val) (fun _ => i) ν a
      b d v w ^ 2) ≤ (box ρ).card * (a ^ 2 * ∑ x ∈ box (2 * (K * r)), twoPoint ν x ^ 2) := by
  classical
  have hv (v : ↥(box ρ)) : (∑ w, Reflection.wick (fun b (v : ↥(box ρ)) => place c b v.val)
      (fun _ => i) ν a b d v w ^ 2) ≤ a ^ 2 * ∑ x ∈ box (2 * (K * r)), twoPoint ν x ^ 2 := by
    have hi : Function.Injective fun w : Site => place c d w - place c b v.val :=
      fun x y hxy => place_injective c d (sub_left_injective hxy)
    calc
      _ ≤ ∑ w : ↥(box ρ), a ^ 2 * twoPoint ν (place c d w.val - place c b v.val) ^ 2 := by
        refine Finset.sum_le_sum fun w _ => ?_
        obtain ⟨h₀, h₁⟩ := wick_le (c := c) hν ha i b d v w
        exact (pow_le_pow_left₀ h₀ h₁ 2).trans_eq (mul_pow _ _ _)
      _ = a ^ 2 * ∑ x ∈ (box ρ).image fun w => place c d w - place c b v.val,
          twoPoint ν x ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_image hi.injOn,
          Finset.sum_coe_sort (box ρ) fun w => twoPoint ν (place c d w - place c b v.val) ^ 2]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ => sq_nonneg _) (sq_nonneg a)
        intro x hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
        exact hp.near b d v.property hw
  refine (Finset.sum_le_sum fun v _ => hv v).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

/-- Every moment of the smeared overlap is bounded in the infinite state. -/
theorem window_moment (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M' W K' Δ) (hK : 2 ≤ K) :
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ᶠ r : ℕ in atTop, ∀ (ρ : ℕ) (c : Site) (i : Fin 2),
      Placed K r ρ c → ∀ n : ℕ, (∫ σ, smear z r ρ c i σ ^ n ∂ν.toMeasure) ≤ C n := by
  obtain ⟨η, B, hη, hB, hg⟩ := strict_regular hν hS h
  obtain ⟨D, hD, hb⟩ := bubble_le hν hη hB hg
  obtain ⟨L, hL, hl⟩ := unit_bound hν hS h
  have hd := pointDecayConstant_pos
  have hK₀ : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  let X := 8 * D * L ^ 2 * (K : ℝ) ^ 6
  let t := (1 + 64 * X)⁻¹
  have hX : 0 < X := by positivity
  have ht : 0 < t := by positivity
  have ht₁ : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let A := pointDecayConstant * (((4 * K ^ 2 : ℕ) : ℝ)) ^ 3 * L
  have hA : 0 ≤ A := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * A)
  refine ⟨fun n => (t⁻¹) ^ n * ((2 : ℝ) ^ N * (n.factorial * (1 / 2 : ℝ) ^ n)),
    fun n => by positivity, ?_⟩
  filter_upwards [hl, eventually_ge_atTop K] with r hr hKr ρ c i hp n
  have hr₀ : 0 < r := by omega
  have hR : r ≤ 2 * (K * r) := by nlinarith
  have hR₀ : 0 < 2 * (K * r) := by omega
  have hu := hr _ hR
  have hρ₀ := card_box_pos ρ
  have hz : 0 < (z (mesh r)).val := (z (mesh r)).property
  have hs := boxSum_pos hν (2 * (K * r))
  set R := 2 * (K * r) with hRd
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR₀
  let a := t * ((z (mesh r)).val ^ 2 / (box ρ).card)
  have ha : 0 ≤ a := by positivity
  have hsize : (R : ℝ) ^ 3 ≤ 8 * (K : ℝ) ^ 6 * (box ρ).card := by
    have h₁ : R ≤ 2 * K ^ 2 * ρ := by
      have := Nat.mul_le_mul_left (2 * K) hp.size
      calc
        _ = 2 * K * r := by rw [hRd]; ring
        _ ≤ 2 * K * (K * ρ) := this
        _ = _ := by ring
    have h₂ : (R : ℝ) ≤ 2 * (K : ℝ) ^ 2 * ρ := by exact_mod_cast h₁
    calc
      _ ≤ (2 * (K : ℝ) ^ 2 * ρ) ^ 3 := pow_le_pow_left₀ hR'.le h₂ 3
      _ = 8 * (K : ℝ) ^ 6 * (ρ : ℝ) ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (card_box_ge ρ) (by positivity)
  have hnon : Nonempty ↥(box ρ) := ⟨⟨0, WallGate.origin_mem ρ⟩⟩
  have hu₀ : 0 ≤ (z (mesh r)).val ^ 2 * (boxSum ν R / (R : ℝ) ^ 3) := by positivity
  have hm := Reflection.moment (fun b (v : ↥(box ρ)) => place c b v.val) (fun _ => i) hν ha hA
    (fun b d v w => (wick_le hν ha i b d v w).1)
    (fun b d hbd => by
      have hc : R ≤ 4 * K ^ 2 * (r / K) := by
        have := (floor_geometry hK hKr).2.2.2
        calc
          _ = 2 * K * r := by rw [hRd]; ring
          _ ≤ 2 * K * (2 * K * (r / K)) := Nat.mul_le_mul_left _ this
          _ = _ := by ring
      have hv (v : ↥(box ρ)) : Reflection.wick (fun b (v : ↥(box ρ)) => place c b v.val)
          (fun _ => i) ν a b d v v ≤
          a * (pointDecayConstant * (((4 * K ^ 2 : ℕ) : ℝ)) ^ 3 * (boxSum ν R / (R : ℝ) ^ 3)) :=
        (wick_le hν ha i b d v v).2.trans (mul_le_mul_of_nonneg_left
          (outside hν hR₀ (by positivity) hc (hp.far (by omega) hr₀ hbd v.property v.property))
          ha)
      refine (Finset.sum_le_sum fun v _ => hv v).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      calc
        _ = t * (pointDecayConstant * (((4 * K ^ 2 : ℕ) : ℝ)) ^ 3 *
            ((z (mesh r)).val ^ 2 * (boxSum ν R / (R : ℝ) ^ 3))) := by
          simp only [a]
          field_simp
        _ ≤ 1 * (pointDecayConstant * (((4 * K ^ 2 : ℕ) : ℝ)) ^ 3 * L) := by gcongr
        _ = A := one_mul _)
    (fun b d => by
      refine (energy hν hp ha i b d).trans ?_
      calc
        _ ≤ (box ρ).card * (a ^ 2 * (D * (boxSum ν R ^ 2 / (R : ℝ) ^ 3))) := by
          gcongr
          exact hb R (by omega)
        _ = t ^ 2 * D * ((z (mesh r)).val ^ 2 * (boxSum ν R / (R : ℝ) ^ 3)) ^ 2 *
            ((R : ℝ) ^ 3 / (box ρ).card) := by
          simp only [a]
          field_simp
        _ ≤ t ^ 2 * D * L ^ 2 * (8 * (K : ℝ) ^ 6) := by
          gcongr
          exact (div_le_iff₀ hρ₀).mpr hsize
        _ = t * (t * X) := by simp only [X]; ring
        _ ≤ 1 * (1 / 64) := by
          refine mul_le_mul ht₁ ?_ (by positivity) zero_le_one
          rw [inv_mul_le_iff₀ (by positivity)]
          linarith
        _ = _ := by norm_num)
    (by linarith : A ≤ (N : ℝ) / 4) n
  have he : (∫ σ, Reflection.overlap (fun b (v : ↥(box ρ)) => place c b v.val) (fun _ => i) a σ ^ n
      ∂ν.toMeasure) = t ^ n * ∫ σ, smear z r ρ c i σ ^ n ∂ν.toMeasure := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    change Reflection.overlap _ _ _ σ ^ n = _
    rw [smear_eq, mul_pow]
  rw [he, ← le_div_iff₀' (by positivity)] at hm
  refine hm.trans_eq ?_
  rw [div_eq_inv_mul, ← inv_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap
end
