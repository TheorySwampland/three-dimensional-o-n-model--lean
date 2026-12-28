module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Spins
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Center

/-!
# The second-order bound next to the bond on the mirror

The averaged normal bond at the origin is a positive folded word. Its wall
mean has a bounded first moment, and the free volume outside a small cube
still contains all sites of the smeared pairs.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation Filter
open Critical.Interaction hiding radius
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold (leg M Positive)
open Stress.Fixed.Gap.Screen.Flow (atom BoundedPrediction)
open StatisticalMechanics (volumeLaw)
open QFTInfra.Field.CorrelationFunction
open Lattice.Bound (Base base)
open Functional (mirror)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M' : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K' : Kernel 2} {Δ : ℝ} {m n q ρ : ℕ} {r : ℕ → ℕ}

private theorem fold_values (t β x y x' y' x'' y'' : ℝ) :
    1 / 2 * (t * (β * (x * y' - y * x')) + t * (β * (x'' * y - y'' * x))) =
      t * β / 4 * ((x + x) * (y' - y'') + (y + y) * (x'' - x')) := by ring

/-- The bond on the mirror in folded coordinates. -/
theorem slot_fold (z : Spacing → Spacing) (r : ℕ) : slot z r (.inr 0) =
    ((mesh r).val⁻¹ ^ 2 * betaChi / 4) •
      (Fold.plus 0 0 * Fold.minus 1 (Pi.single 0 1) + Fold.plus 1 0 * Fold.minus 0 (Pi.single 0 1)) := by
  have hz : M (0 : Site) = 0 := Fold.M_fixed rfl
  have he : M (Pi.single 0 1 : Site) = -Pi.single 0 1 := by
    funext i
    rw [Fold.M_apply]
    by_cases hi : i = 0
    · subst i
      simp
    · simp [hi]
  rw [slot_bond, ite_eq_left rfl]
  funext σ
  change 1 / 2 * ((mesh r).val⁻¹ ^ 2 * atom 0 σ + (mesh r).val⁻¹ ^ 2 *
    atom 0 fun x => σ (-Pi.single 0 1 + x)) = (mesh r).val⁻¹ ^ 2 * betaChi / 4 *
      ((leg 0 0 σ + leg 0 (M 0) σ) * Fold.minus 1 (Pi.single 0 1) σ +
        (leg 1 0 σ + leg 1 (M 0) σ) * Fold.minus 0 (Pi.single 0 1) σ)
  rw [PointSplitting.atom_cross, PointSplitting.atom_cross, hz]
  unfold Fold.minus
  rw [ite_eq_left rfl, ite_eq_right (by decide), he]
  simp only [PointSplitting.cross, leg, Pi.sub_apply, add_zero, neg_add_cancel]
  exact fold_values _ _ _ _ _ _ _ _

theorem slot_positive (z : Spacing → Spacing) (r : ℕ) : Positive (slot z r (.inr 0)) := by
  rw [slot_fold]
  have hβ := NonGaussian.Threshold.betaChi_pos
  have hm := (mesh r).property
  exact .smul (by positivity) (((Positive.plus 0 0).mul (.minus 1 _ (by simp))).add
    ((Positive.plus 1 0).mul (.minus 0 _ (by simp))))

theorem bond_head (z : Spacing → Spacing) (r : ℕ) :
    head z r (fun _ : Fin 1 => .inr 0) (fun _ => 0) = slot z r (.inr 0) := by
  unfold head
  rw [Fin.prod_univ_one]
  funext σ
  exact congrArg (slot z r (.inr 0)) (funext fun x => congrArg σ (zero_add x))

/-- The mirror bond next to the square of the smeared pairs. -/
theorem bond_prediction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M' W K' Δ) (ht : BoundedTwist)
    (hb : BoundedPrediction) (hr : Tendsto r atTop atTop) (i : Fin m → Fin 2) {p : Config 2 m}
    {δ : ℝ} (hδ : 0 < δ) (hp₀ : ∀ k, δ ≤ ‖p k‖) {κ ε : ℝ} {K N : ℕ} (hK : 2 ≤ K)
    (hε : ε ≤ δ / 8) (hN : ‖p‖ + δ + 2 ≤ N) :
    ∃ B : ℝ, ∀ᶠ j in atTop, ∀ c : Fin m → Site, (∀ k, Placed K (r j) ⌊κ * r j⌋₊ (c k) ∧
      ∀ v ∈ box ⌊κ * r j⌋₊, dist (position (mesh (r j)) (c k + v)) (p k) ≤ ε) →
        DependsOn (slot z (r j) (.inr 0) * smears z (r j) ⌊κ * r j⌋₊ c i ^ 2)
          (box (N * r j) : Set Site) ∧
        prediction (slot z (r j) (.inr 0) * smears z (r j) ⌊κ * r j⌋₊ c i ^ 2) (N * r j) ≤ B := by
  let κ₀ := min (δ / 32) 1
  have hκ₀ : 0 < κ₀ := by positivity
  have hκ₁ : κ₀ ≤ δ / 32 := min_le_left _ _
  obtain ⟨D, hD, hd⟩ := bond_profile ht hb
  obtain ⟨C, hC, hc⟩ := smears_square hν hS h hK m
  obtain ⟨A₁, hA₁, ha₁⟩ := WallGate.cost_inner ht
  obtain ⟨A₂, hA₂, ha₂⟩ := WallGate.cost_outer ht
  let t (j : ℕ) := ⌊κ₀ * r j⌋₊
  have htop : Tendsto t atTop atTop := tendsto_nat_floor_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp hr).const_mul_atTop hκ₀)
  refine ⟨A₁ * A₂ * (D * (2 / κ₀) ^ 2) * C, ?_⟩
  filter_upwards [hr.eventually hc, htop.eventually ha₂, htop.eventually_ge_atTop 16,
    hr.eventually_gt_atTop 1] with j e₂ e₃ e₄ e₅ c hp
  have hr₀ : 0 < r j := by omega
  have hr' : (1 : ℝ) < r j := by exact_mod_cast e₅
  have ht₁ : (t j : ℝ) ≤ κ₀ * r j := Nat.floor_le (by positivity)
  have ht₂ : κ₀ * r j ≤ 2 * t j := by
    have h₁ : κ₀ * r j < t j + 1 := Nat.lt_floor_add_one _
    have h₂ : (16 : ℝ) ≤ t j := by exact_mod_cast e₄
    linarith
  have ht₃ : t j ≤ r j := by
    have := ht₁.trans (mul_le_of_le_one_left (by linarith) (min_le_right _ _))
    exact_mod_cast this
  have ht₄ : (8 * t j : ℝ) ≤ δ / 4 * r j := by
    have := mul_le_mul_of_nonneg_right hκ₁ (show (0 : ℝ) ≤ r j by linarith)
    linarith
  have hN₁ : (2 : ℝ) ≤ N := by linarith [norm_nonneg p]
  have hN₂ : 2 ≤ N := by exact_mod_cast hN₁
  have h8 : 8 * t j < N * r j := by
    have h₁ : (8 * t j : ℝ) < N * r j := by
      refine ht₄.trans_lt ?_
      have := norm_nonneg p
      exact mul_lt_mul_of_pos_right (by linarith) (by linarith)
    exact_mod_cast h₁
  let H : Observable := smears z (r j) ⌊κ * r j⌋₊ c i ^ 2
  have hH : IsBoundedObservable H :=
    .of_continuous ((smears_continuous z (r j) ⌊κ * r j⌋₊ c i).pow 2)
  have hpc := fun k => (hp k).2
  have hsite : sites ⌊κ * r j⌋₊ c ⊆ (box (N * r j) : Set Site) := sites_box hr₀ hpc (by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hfar {w : Site} (hw : w ∈ sites ⌊κ * r j⌋₊ c) : w ∉ box (8 * t j) := by
    intro hwb
    have h₁ : ‖position (mesh (r j)) w‖ ≤ δ / 4 := by
      have h₂ := position_dist hr₀ w 0
      rw [position_zero, dist_zero_right, sub_zero] at h₂
      have h₃ : ‖w‖ ≤ ((8 * t j : ℕ) : ℝ) := mem_box_norm.mp hwb
      push_cast at h₃
      exact le_of_mul_le_mul_right (h₂.le.trans (h₃.trans ht₄)) (by linarith)
    obtain ⟨k, hk | hk⟩ := sites_near hpc hw
    · have h₂ := norm_le_norm_add_norm_sub' (p k) (position (mesh (r j)) w)
      rw [← dist_eq_norm, dist_comm] at h₂
      linarith [hp₀ k]
    · have h₂ := norm_le_norm_add_norm_sub' (mirror (p k)) (position (mesh (r j)) w)
      rw [← dist_eq_norm, dist_comm, Functional.mirror_norm] at h₂
      linarith [hp₀ k]
  have hsH : DependsOn H (sites ⌊κ * r j⌋₊ c) := fun σ τ he =>
    congrArg (· ^ 2) (smears_support z (r j) ⌊κ * r j⌋₊ c i he)
  have hF := slot_bounded z (r j) (.inr 0)
  have hs := slot_support z (r j) (.inr 0)
  have hpr := prediction_exterior (F := slot z (r j) (.inr 0)) (H := H) (t := t j)
    (R := N * r j) (by omega) h8 hA₁ hA₂ (ha₁ _ (by omega)) (e₃ _ (by omega)) hF
    (hs.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega)))) hH
    (hsH.mono fun w hw => Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
      ⟨Critical.Cut.box_subset (by omega) (hsite hw), hfar hw⟩))
  have hint : (∫ σ, |H σ| ∂(WallGate.outside (t j) (N * r j)).toMeasure) ≤ C := by
    have he : ∀ σ, |H σ| = smears z (r j) ⌊κ * r j⌋₊ c i σ ^ 2 := fun σ =>
      abs_of_nonneg (sq_nonneg _)
    simp only [he]
    refine e₂ _ c i (box (4 * (N * r j)) \ box (4 * t j)) (fun k => (hp k).1) fun k b v hv => ?_
    have hw : place (c k) b v ∈ sites ⌊κ * r j⌋₊ c := ⟨k, b, v, hv, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨Critical.Cut.box_subset (by omega) (hsite hw), fun hm =>
      hfar hw (Critical.Cut.box_subset (by omega) hm)⟩
  have hpb : prediction (slot z (r j) (.inr 0)) (t j) ≤ D * (2 / κ₀) ^ 2 := by
    obtain ⟨w, hw⟩ := hd z (r j) hr₀ 0
    refine (hw.bound _ e₄).trans ((hw.below _ (by omega) ht₃).trans ?_)
    have ht₀ : (0 : ℝ) < t j := by exact_mod_cast (by omega : 0 < t j)
    rw [Real.rpow_two]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) hD.le
    rw [div_le_div_iff₀ ht₀ hκ₀]
    linarith
  constructor
  · intro σ τ he
    have h₁ : H σ = H τ := (hsH.mono hsite) he
    have h₂ : slot z (r j) (.inr 0) σ = slot z (r j) (.inr 0) τ :=
      (hs.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega)))) he
    exact congrArg₂ (· * ·) h₂ h₁
  · refine hpr.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpb (by positivity)) hint
      (integral_nonneg_of_ae (.of_forall fun σ => abs_nonneg _)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap
end
