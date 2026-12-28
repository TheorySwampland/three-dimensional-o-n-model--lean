module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Vanish
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Decouple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-!
# Regions of the letters and of the pairs

The sites of the smeared pairs stay near their points and near the mirror
images. The largest wall mean of one spin at a fixed fraction of the
resolution is bounded in magnetic units.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation Filter
open Critical.Interaction hiding radius
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Stress.Fixed.Construction.Displacement.Fold (leg M)
open Scaling.Thermal.Dose (arm arm_nonneg)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open QFTInfra.Field.CorrelationFunction
open Functional (mirror)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M' : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K' : Kernel 2} {Δ : ℝ} {m r ρ n : ℕ}

theorem position_dist {r : ℕ} (hr : 0 < r) (x y : Site) :
    dist (position (mesh r) x) (position (mesh r) y) * r = ‖x - y‖ := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have he : position (mesh r) x - position (mesh r) y =
      (r : ℝ)⁻¹ • fun i => (((x - y) i : ℤ) : ℝ) := by
    funext i
    change (mesh r).val * (x i : ℝ) - (mesh r).val * (y i : ℝ) = (r : ℝ)⁻¹ * (((x - y) i : ℤ) : ℝ)
    rw [mesh_val hr, Pi.sub_apply]
    push_cast
    ring
  have hn : ‖fun i => (((x - y) i : ℤ) : ℝ)‖ = ‖x - y‖ := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
    · exact (Int.norm_eq_abs _ ▸ Real.norm_eq_abs _).le.trans (norm_le_pi_norm (x - y) i)
    · exact (Int.norm_eq_abs _ ▸ (Real.norm_eq_abs _).ge).trans
        (norm_le_pi_norm (fun i => (((x - y) i : ℤ) : ℝ)) i)
  rw [dist_eq_norm, he, norm_smul, hn, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr')]
  field_simp

theorem position_zero (t : Spacing) : position t 0 = 0 := by
  funext i
  simp [position]

theorem mem_box_position {r : ℕ} (hr : 0 < r) {x : Site} {R : ℝ}
    (hx : ‖position (mesh r) x‖ ≤ R) (hn : R * r ≤ n) : x ∈ box n := by
  have h := position_dist hr x 0
  rw [position_zero, dist_zero_right, sub_zero] at h
  exact mem_box_norm.mpr (h.symm.le.trans ((mul_le_mul_of_nonneg_right hx
    (Nat.cast_nonneg r)).trans hn))

/-- The sites read by the smeared pairs. -/
def sites (ρ : ℕ) (c : Fin m → Site) : Set Site :=
  {w | ∃ k b, ∃ v ∈ box ρ, w = place (c k) b v}

theorem smears_support (z : Spacing → Spacing) (r ρ : ℕ) (c : Fin m → Site) (i : Fin m → Fin 2) :
    DependsOn (smears z r ρ c i) (sites ρ c) := by
  intro σ τ hs
  rw [smears_apply, smears_apply]
  refine Finset.prod_congr rfl fun k _ => ?_
  unfold smear
  rw [Pi.smul_apply, Pi.smul_apply, Finset.sum_apply, Finset.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun v hv => ?_)
  change (σ (c k + v)).val (i k) * (σ (M (c k + v))).val (i k) =
    (τ (c k + v)).val (i k) * (τ (M (c k + v))).val (i k)
  rw [hs (c k + v) ⟨k, 0, v, hv, rfl⟩, hs (M (c k + v)) ⟨k, 1, v, hv, rfl⟩]

theorem mirror_dist (x y : Point 2) : dist (mirror x) (mirror y) = dist x y := by
  have hle (x y : Point 2) : dist (mirror x) (mirror y) ≤ dist x y := by
    refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
    by_cases hi : i = 0
    · subst i
      rw [Functional.mirror_zero_coord, Functional.mirror_zero_coord, dist_neg_neg]
      exact dist_le_pi_dist x y 0
    · rw [Functional.mirror_ne_coord _ hi, Functional.mirror_ne_coord _ hi]
      exact dist_le_pi_dist x y i
  refine le_antisymm (hle x y) ?_
  simpa only [Functional.mirror_mirror] using hle (mirror x) (mirror y)

/-- Every site of the pairs is near one of the points or its mirror image. -/
theorem sites_near {c : Fin m → Site} {p : Config 2 m} {ε : ℝ}
    (h : ∀ k, ∀ v ∈ box ρ, dist (position (mesh r) (c k + v)) (p k) ≤ ε) {w : Site}
    (hw : w ∈ sites ρ c) : ∃ k, dist (position (mesh r) w) (p k) ≤ ε ∨
      dist (position (mesh r) w) (mirror (p k)) ≤ ε := by
  obtain ⟨k, b, v, hv, rfl⟩ := hw
  refine ⟨k, ?_⟩
  unfold place
  split
  · exact .inl (h k v hv)
  · right
    rw [position_mirror, mirror_dist]
    exact h k v hv

/-- The square of the largest wall mean of one normalized spin. -/
theorem arm_unit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M' W K' Δ) (ht : BoundedTwist) {κ : ℝ} (hκ : 0 < κ)
    (hκ' : κ ≤ 1 / 2) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℕ in atTop,
      (z (mesh r)).val ^ 2 * arm betaChi (box ⌊κ * r⌋₊) 0 ^ 2 ≤ D := by
  obtain ⟨C, hC, hc⟩ := WallGate.cost_inner ht
  obtain ⟨L, hL, hl⟩ := unit_bound hν hS h
  have hb := Stress.Fixed.Shell.Arm.bound hν hC ((eventually_ge_atTop 2).mono hc)
  have hs : Tendsto (fun r : ℕ => ⌊κ * r⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hκ))
  refine ⟨(32 * C) ^ 2 * (L / κ ^ 3), by positivity, ?_⟩
  filter_upwards [hl, hs.eventually hb, eventually_ge_atTop 2] with r h₁ h₂ hr
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set s := ⌊κ * r⌋₊ + 1 with hsd
  have hs₁ : κ * r ≤ s := by
    have := (Nat.lt_floor_add_one (κ * r)).le
    rw [hsd]
    push_cast
    exact this
  have hs₂ : s ≤ r := by
    have h₃ : (⌊κ * r⌋₊ : ℝ) ≤ κ * r := Nat.floor_le (by positivity)
    have : ((s : ℕ) : ℝ) ≤ r := by
      rw [hsd]
      push_cast
      nlinarith
    exact_mod_cast this
  rw [Nat.add_sub_cancel] at h₂
  have ha := arm_nonneg (β := betaChi) NonGaussian.Threshold.betaChi_pos.le
    (WallGate.origin_mem ⌊κ * r⌋₊)
  have hX := Threshold.boxSum_pos hν s
  have hY := Threshold.boxSum_pos hν r
  have hsp : 0 < κ * r := by positivity
  have hdens : boxSum ν s / (s : ℝ) ^ 3 ≤ κ⁻¹ ^ 3 * (boxSum ν r / (r : ℝ) ^ 3) := by
    calc
      _ ≤ boxSum ν r / (κ * r) ^ 3 :=
        div_le_div₀ hY.le (Threshold.boxSum_mono hν hs₂) (by positivity)
          (pow_le_pow_left₀ hsp.le hs₁ 3)
      _ = _ := by field_simp
  have hz : 0 < (z (mesh r)).val := (z (mesh r)).property
  calc
    _ ≤ (z (mesh r)).val ^ 2 * ((32 * C) * Real.sqrt (boxSum ν s / (s : ℝ) ^ 3)) ^ 2 := by
      gcongr
    _ = (32 * C) ^ 2 * ((z (mesh r)).val ^ 2 * (boxSum ν s / (s : ℝ) ^ 3)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    _ ≤ (32 * C) ^ 2 * ((z (mesh r)).val ^ 2 * (κ⁻¹ ^ 3 * (boxSum ν r / (r : ℝ) ^ 3))) := by
      gcongr
    _ = (32 * C) ^ 2 * (κ⁻¹ ^ 3 * ((z (mesh r)).val ^ 2 * (boxSum ν r / (r : ℝ) ^ 3))) := by ring
    _ ≤ (32 * C) ^ 2 * (κ⁻¹ ^ 3 * L) := by
      gcongr
      exact h₁ r le_rfl
    _ = _ := by
      rw [inv_pow, div_eq_inv_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap
end
