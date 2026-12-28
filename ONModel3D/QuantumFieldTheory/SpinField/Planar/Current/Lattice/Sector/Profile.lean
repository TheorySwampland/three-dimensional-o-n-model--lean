module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Difference

/-!
# Profiles of one letter

The prediction of each letter lies below a profile which grows after
multiplication with a fixed power. Hence the difference bound applies to
all letters, at every radius above a fixed number of sites.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open QFTInfra.LatticeMaximalCorrelation (shift axisReflection)
open Displacement.Fold (both pair side window scale top offset M skew)
open Displacement.Posterior (Local)
open Displacement.Report.Projection (turn)
open scoped Topology

open Critical.Interaction hiding radius
open Scaling
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction QFTInfra.Foundation
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Lattice.Bound (Base base base_bounded base_support)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

theorem slot_spin (z : Spacing → Spacing) (r : ℕ) (i : Fin 2) :
    slot z r (.inl i) = base z (mesh r) (.inl i) := by
  rw [slot]

theorem slot_bond (z : Spacing → Spacing) (r : ℕ) (i : Fin 3) : slot z r (.inr i) =
    if i = 0 then (1 / 2 : ℝ) • (base z (mesh r) (.inr 0) +
      shift (-Pi.single 0 1) (base z (mesh r) (.inr 0))) else base z (mesh r) (.inr i) := by
  rw [slot]

theorem slot_bounded (z : Spacing → Spacing) (r : ℕ) (b : Base) :
    IsBoundedObservable (slot z r b) := by
  cases b with
  | inl i =>
    rw [slot_spin]
    exact base_bounded z _ _
  | inr i =>
    rw [slot_bond]
    split
    · have hs : IsBoundedObservable (shift (-Pi.single 0 1) (base z (mesh r) (.inr 0))) :=
        (base_bounded z (mesh r) (.inr 0)).translate _
      exact ((base_bounded z (mesh r) (.inr 0)).add hs).smul _
    · exact base_bounded z _ _

theorem slot_support (z : Spacing → Spacing) (r : ℕ) (b : Base) :
    DependsOn (slot z r b) (box 2 : Set Site) := by
  have h (b : Base) := (base_support z (mesh r) b).mono
    (Finset.coe_subset.mpr (Cut.box_subset (by norm_num : 1 ≤ 2)))
  have hu : (-Pi.single 0 1 : Site) ∈ box 1 := by
    refine box_real.mpr ?_
    rw [norm_neg, Pi.norm_single]
    simp
  cases b with
  | inl i =>
    rw [slot_spin]
    exact h _
  | inr i =>
    rw [slot_bond]
    split
    · have hs := ((⟨base_bounded z (mesh r) (.inr 0), base_support z (mesh r) (.inr 0)⟩ :
        Local 1 _).translate hu).depends
      intro σ τ he
      simp only [Pi.smul_apply, Pi.add_apply, h _ he, hs he]
    · exact h _

/-- The profile of one letter with the power κ below the resolution, the
power p above it, and the constant D. -/
structure Profile (κ p D : ℝ) (r : ℕ) (X : Observable) (w : ℕ → ℝ) : Prop where
  rises : Rises κ 16 w
  nonneg : ∀ n, 16 ≤ n → 0 ≤ w n
  bound : ∀ n, 16 ≤ n → prediction X n ≤ w n
  above : ∀ n, r ≤ n → w n ≤ D * ((r : ℝ) / n) ^ p
  below : ∀ n, 1 ≤ n → n ≤ r → w n ≤ D * ((r : ℝ) / n) ^ κ

theorem spin_profile (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist) :
    ∃ θ D : ℝ, 1 / 2 < θ ∧ θ < 3 / 4 ∧ 0 < D ∧ ∀ᶠ r : ℕ in atTop, ∀ i : Fin 2,
      ∃ w, Profile (7 / 8) θ D r (slot z r (.inl i)) w := by
  obtain ⟨A, hA, ha⟩ := spin_below hν hS h ht
  obtain ⟨θ, B, hθ, hθ', hB, hb⟩ := spin_above hν hS h ht
  let D := max A B
  have hD : 0 < D := lt_max_of_lt_left hA
  refine ⟨θ, D, hθ, hθ', hD, ?_⟩
  filter_upwards [ha, hb, eventually_ge_atTop 1] with r h₁ h₂ hr i
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have hform (n : ℕ) (hn : 1 ≤ n) (p : ℝ) : (n : ℝ) ^ (7 / 8 : ℝ) * ((r : ℝ) / n) ^ p =
      (r : ℝ) ^ p * (n : ℝ) ^ (7 / 8 - p) := by
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.div_rpow hr₀.le hn₀.le, Real.rpow_sub hn₀]
    field_simp
  refine ⟨fun n => D * max (((r : ℝ) / n) ^ (7 / 8 : ℝ)) (((r : ℝ) / n) ^ θ), ?_, ?_, ?_, ?_, ?_⟩
  · intro m n hm hmn
    have hm₁ : 1 ≤ m := by omega
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm₁
    have hswap (k : ℕ) (x y : ℝ) : (k : ℝ) ^ (7 / 8 : ℝ) * (D * max x y) =
        D * max ((k : ℝ) ^ (7 / 8 : ℝ) * x) ((k : ℝ) ^ (7 / 8 : ℝ) * y) := by
      rw [mul_left_comm, mul_max_of_nonneg _ _ (by positivity : 0 ≤ (k : ℝ) ^ (7 / 8 : ℝ))]
    rw [hswap, hswap, hform m hm₁, hform n (by omega), hform m hm₁, hform n (by omega)]
    refine mul_le_mul_of_nonneg_left (max_le_max ?_ ?_) hD.le
    · simp
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm₀.le hmn' (by linarith))
        (by positivity)
  · intro n _
    positivity
  · intro n hn
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [slot_spin]
    rcases le_total n r with hnr | hnr
    · exact (h₁ i n (by omega) hnr).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
        (by positivity) hD.le)
    · exact (h₂ i n hnr).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _)
        (by positivity) hD.le)
  · intro n hn
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    refine mul_le_mul_of_nonneg_left (max_le ?_ le_rfl) hD.le
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one hn₀).mpr (by exact_mod_cast hn)) (by linarith)
  · intro n hn hnr
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
    refine mul_le_mul_of_nonneg_left (max_le le_rfl ?_) hD.le
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hn₀).mpr (by exact_mod_cast hnr))
      (by linarith)

theorem bond_profile (ht : BoundedTwist) (hp : BoundedPrediction) :
    ∃ D : ℝ, 0 < D ∧ ∀ (z : Spacing → Spacing) (r : ℕ), 0 < r → ∀ i : Fin 3,
      ∃ w, Profile 2 2 D r (slot z r (.inr i)) w := by
  obtain ⟨B, hB, hb⟩ := bond_all hp
  obtain ⟨P, hP, hc⟩ := WallGate.heatedPinning ht
  let D := B * (1 + P * 256)
  have hD : 0 < D := by positivity
  have hBD : B ≤ D := le_mul_of_one_le_right hB.le (by linarith [mul_pos hP (by norm_num : (0:ℝ) < 256)])
  refine ⟨D, hD, fun z r hr i => ⟨fun n => D * ((r : ℝ) / n) ^ (2 : ℝ), ?_, ?_, ?_,
    fun _ _ => le_rfl, fun _ _ _ => le_rfl⟩⟩
  · intro m n hm hmn
    have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    refine le_of_eq ?_
    simp only [Real.rpow_two]
    field_simp
  · intro n _
    positivity
  · intro n hn
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [Real.rpow_two]
    have hsimple (i : Fin 3) : prediction (base z (mesh r) (.inr i)) n ≤ B * ((r : ℝ) / n) ^ 2 :=
      hb z r hr i n (by omega)
    rw [slot_bond]
    split
    · have hu : ‖(-Pi.single 0 1 : Site)‖ = 1 := by
        rw [norm_neg, Pi.norm_single]
        simp
      have h₁ := shift_prediction (v := -Pi.single 0 1) hP
        (fun q hq => (hc betaChi Threshold.betaChi_pos.le le_rfl q hq).1)
        (base_bounded z (mesh r) (.inr 0)) (by omega : 0 < n / 8) (s := n)
        (dependsOn_box_mono (by omega) (base_support z (mesh r) (.inr 0)))
        (by
          rw [hu]
          exact_mod_cast (by omega : 1 + 4 * (n / 8) ≤ n - 1)) (by omega)
      have h₂ := hb z r hr 0 (n / 8) (by omega)
      have hq₀ : (0 : ℝ) < ((n / 8 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 8)
      have h₃ : (r : ℝ) / ((n / 8 : ℕ) : ℝ) ≤ 16 * ((r : ℝ) / n) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hq₀ hn₀]
        have : (n : ℝ) ≤ 16 * ((n / 8 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 16 * (n / 8))
        calc
          (r : ℝ) * n ≤ r * (16 * ((n / 8 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left this (Nat.cast_nonneg r)
          _ = _ := by ring
      have h₄ : prediction (shift (-Pi.single 0 1) (base z (mesh r) (.inr 0))) n ≤
          P * (B * (256 * ((r : ℝ) / n) ^ 2)) := by
        refine h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans ?_) hP.le)
        refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) h₃ 2).trans_eq ?_) hB.le
        ring
      have h₅ := prediction_add_le (base_bounded z (mesh r) (.inr 0))
        ((base_bounded z (mesh r) (.inr 0)).translate (-Pi.single 0 1)) n
      change prediction (_ + shift (-Pi.single 0 1) (base z (mesh r) (.inr 0))) n ≤
        _ + prediction (shift (-Pi.single 0 1) (base z (mesh r) (.inr 0))) n at h₅
      rw [prediction_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h₆ := hsimple 0
      have h₇ : D * ((r : ℝ) / n) ^ 2 = B * ((r : ℝ) / n) ^ 2 +
          P * (B * (256 * ((r : ℝ) / n) ^ 2)) := by
        unfold D
        ring
      have h₈ : 0 ≤ D * ((r : ℝ) / n) ^ 2 := by positivity
      linarith only [h₄, h₅, h₆, h₇, h₈]
    · exact (hsimple i).trans (mul_le_mul_of_nonneg_right hBD (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
