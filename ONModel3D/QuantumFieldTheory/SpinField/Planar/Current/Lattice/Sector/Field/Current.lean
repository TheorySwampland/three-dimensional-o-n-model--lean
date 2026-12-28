module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Follow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Cell

/-!
# One bond is not seen by the source

The mirror norm of a single bond decays with the second power of the
distance. The source is larger than this power by a factor which tends to
infinity along the extremal sequence.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Field

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation Filter
open Critical.Interaction hiding radius
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Shell (mirror mirror_nonneg)
open Scaling.Collision (cell)
open QFTInfra.LatticeMaximalCorrelation (shift axisReflection)
open Lattice.Bound (Base)
open Functional (Word bondAt)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {a b : ℕ}
  {η : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

/-- The mirror norm of a bond at a site of bounded position. -/
theorem bond_mirror (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (ht : BoundedTwist) (hb : BoundedPrediction) (i : Fin 3) (p : Point 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
      InBox ν (h j) (shift (cell (mesh (r j)) p) (slot z (r j) (.inr i))) ∧
      mirror ν (shift (cell (mesh (r j)) p) (slot z (r j) (.inr i))) (h j) ≤
        C * ((r j : ℝ) / h j) ^ 2 := by
  obtain ⟨D, hD, hd⟩ := bond_profile ht hb
  obtain ⟨P, hP, hc⟩ := WallGate.heatedPinning ht
  have hc' : ∀ n : ℕ, 0 < n → WallGate.Cost betaChi (box (4 * n)) (box n)
      (cubeWall (4 * n)) P := fun n hn =>
    (hc betaChi NonGaussian.Threshold.betaChi_pos.le le_rfl n hn).1
  obtain ⟨E, hE, hm⟩ := Shell.mirror_bound_of_twist hν ht
  refine ⟨E * (P * (D * 100 ^ 2)), by positivity, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (100 * (‖p‖ + 20))
  filter_upwards [eventually_ge_atTop (N + 2000)] with j hj
  have hr := he.large j
  have hh := he.distant j
  have hr₀ : 0 < r j := by omega
  have hr' : (0 : ℝ) < r j := by exact_mod_cast hr₀
  have hjh : (N + 2000) * r j ≤ h j := (Nat.mul_le_mul_right _ hj).trans hh
  have hh₀ : 2000 ≤ h j := by nlinarith
  have hh' : (0 : ℝ) < h j := by exact_mod_cast (by omega : 0 < h j)
  let s := h j / 9
  let q := s / 8
  have hs₁ : 9 * s ≤ h j := Nat.mul_div_le _ _
  have hs₂ : h j < 9 * s + 9 := by have := Nat.div_add_mod (h j) 9; have := Nat.mod_lt (h j) (show 0 < 9 by omega); omega
  have hq₁ : 8 * q ≤ s := Nat.mul_div_le _ _
  have hq₂ : s < 8 * q + 8 := by have := Nat.div_add_mod s 8; have := Nat.mod_lt s (show 0 < 8 by omega); omega
  have hq₃ : h j ≤ 100 * q := by omega
  have hrq : r j ≤ q := by nlinarith
  have hpn : ‖cell (mesh (r j)) p‖ ≤ ‖p‖ * r j + 1 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
    obtain ⟨c₁, c₂⟩ : p k * r j - 1 < cell (mesh (r j)) p k ∧
        (cell (mesh (r j)) p k : ℝ) ≤ p k * r j := by
      have he : p k / (mesh (r j)).val = p k * r j := by
        rw [Response.mesh_val hr₀, div_inv_eq_mul]
      change p k * r j - 1 < (⌊p k / (mesh (r j)).val⌋ : ℝ) ∧ (⌊p k / (mesh (r j)).val⌋ : ℝ) ≤ _
      rw [he]
      exact ⟨Int.sub_one_lt_floor _, Int.floor_le _⟩
    obtain ⟨d₁, d₂⟩ := abs_le.mp (norm_le_pi_norm p k)
    have e₁ := mul_le_mul_of_nonneg_right d₁ hr'.le
    have e₂ := mul_le_mul_of_nonneg_right d₂ hr'.le
    rw [Int.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hv : ‖cell (mesh (r j)) p‖ + ((4 * q : ℕ) : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by
    have h₁ : (100 * (‖p‖ + 20)) * r j ≤ h j := by
      have h₂ : ((N : ℝ) + 2000) * r j ≤ h j := by exact_mod_cast hjh
      nlinarith
    have h₃ : (h j : ℝ) < 9 * s + 9 := by exact_mod_cast hs₂
    have h₄ : (8 * q : ℝ) ≤ s := by exact_mod_cast hq₁
    have h₅ : (1 : ℝ) ≤ r j := by exact_mod_cast hr₀
    rw [Nat.cast_sub (by omega)]
    push_cast
    nlinarith [norm_nonneg p]
  have hX := slot_bounded z (r j) (.inr i)
  have hsq : DependsOn (slot z (r j) (.inr i)) (box q : Set Site) :=
    (slot_support z (r j) (.inr i)).mono (Finset.coe_subset.mpr
      (Critical.Cut.box_subset (by omega)))
  have hsp := shift_prediction hP hc' hX (by omega) hsq hv (by omega)
  have hmove : InBox ν s (shift (cell (mesh (r j)) p) (slot z (r j) (.inr i))) := by
    have hu : cell (mesh (r j)) p ∈ box (s - q) := box_real.mpr (by
      rw [Nat.cast_sub (by omega)]
      rw [Nat.cast_sub (by omega)] at hv
      push_cast at hv
      have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      linarith)
    have hh := (inBox_bounded ν hX hsq).move hν hu
    rwa [show q + (s - q) = s by omega] at hh
  refine ⟨hmove.enlarge (by omega), (hm s (by omega) _ hmove.measurable hmove.memLp
    hmove.dependsOn (h j) (by omega)).trans ?_⟩
  obtain ⟨w, hw⟩ := hd z (r j) hr₀ i
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hpq : prediction (slot z (r j) (.inr i)) q ≤ D * ((r j : ℝ) / q) ^ 2 := by
    have := (hw.bound q (by omega)).trans (hw.above q hrq)
    rwa [Real.rpow_two] at this
  have hrh : ((r j : ℝ) / q) ^ 2 ≤ 100 ^ 2 * ((r j : ℝ) / h j) ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [← mul_div_assoc, div_le_div_iff₀ hq₀ hh']
    have : (h j : ℝ) ≤ 100 * q := by exact_mod_cast hq₃
    nlinarith
  calc
    _ ≤ E * (P * (D * (100 ^ 2 * ((r j : ℝ) / h j) ^ 2))) := by
      gcongr
      exact hsp.trans (mul_le_mul_of_nonneg_left (hpq.trans
        (mul_le_mul_of_nonneg_left hrh hD.le)) hP.le)
    _ = _ := by ring

theorem current (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (ht : BoundedTwist) (hb : BoundedPrediction) (i : Fin 3) (p : Point 2) :
    functional ν z a b r h (bondAt i p) = 0 := by
  obtain ⟨C, hC, hc⟩ := bond_mirror (z := z) he hν ht hb i p
  have hη := he.positive
  let X (j : ℕ) := shift (cell (mesh (r j)) p) (slot z (r j) (.inr i))
  have hread (j : ℕ) : reading z (r j) (bondAt i p) = X j := by
    unfold reading bondAt
    rw [Multiset.map_singleton, Multiset.prod_singleton]
    rfl
  have hbound : ∀ᶠ j in atTop, |ratio ν a b r h X j| ≤ C / η / A j := by
    filter_upwards [hc, eventually_ge_atTop 6] with j hj hj₁
    obtain ⟨hbox, hmir⟩ := hj
    have hr := he.large j
    have hd := he.distant j
    have hr' : (0 : ℝ) < r j := by exact_mod_cast (by omega : 0 < r j)
    have hh' : (0 : ℝ) < h j := by
      have : 0 < h j := by nlinarith
      exact_mod_cast this
    have hA : 0 < A j := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < j) : (0 : ℝ) < j) (he.amplitude j)
    have hm := he.amount_pos j
    have hol : InBox ν (h j) (odds ν a b (r j)) :=
      ((odds_test ν a b (r j)).local ν).enlarge ((Nat.mul_le_mul_right _ hj₁).trans hd)
    have hpair (s : ℝ) (hs : |s| = 1) : s * (∫ σ, X j σ * far ν a b (r j) (h j) σ
        ∂ν.toMeasure) ≤ mirror ν (X j) (h j) * amount ν a b (r j) (h j) := by
      have hh := Shell.mirror_pair_le hν (hbox.smul s).measurable (hbox.smul s).memLp
        (hbox.smul s).dependsOn hol.measurable hol.memLp hol.dependsOn le_rfl
      rw [Shell.mirror_smul, hs, one_mul] at hh
      refine le_trans (le_of_eq ?_) hh
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun σ => by
        simp only [X, Pi.smul_apply, smul_eq_mul, far, mul_assoc])
    have habs : |∫ σ, X j σ * far ν a b (r j) (h j) σ ∂ν.toMeasure| ≤
        mirror ν (X j) (h j) * amount ν a b (r j) (h j) :=
      abs_le'.mpr ⟨by simpa using hpair 1 (by simp), by simpa using hpair (-1) (by simp)⟩
    have hex : A j * ((r j : ℝ) / h j) ^ 2 * η < amount ν a b (r j) (h j) := by
      have hh := he.exceeds j
      unfold bound at hh
      rwa [Real.rpow_two] at hh
    unfold ratio
    rw [abs_div, abs_of_pos (sq_pos_of_pos hm), div_le_iff₀ (sq_pos_of_pos hm)]
    refine habs.trans ?_
    rw [sq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (hmir.trans ?_) hm.le
    calc
      _ = C / η / A j * (A j * ((r j : ℝ) / h j) ^ 2 * η) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hex.le (by positivity)
  have hlim : Tendsto (fun j => C / η / A j) atTop (𝓝 0) :=
    (tendsto_atTop_mono he.amplitude tendsto_natCast_atTop_atTop).const_div_atTop _
  have hz : Tendsto (ratio ν a b r h X) (hyperfilter ℕ) (𝓝 0) :=
    squeeze_zero_norm' (hyper_le hbound) (hlim.mono_left fun _ hs => hyper_le hs)
  unfold functional value
  simp only [hread]
  exact hz.limUnder_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Field
end
