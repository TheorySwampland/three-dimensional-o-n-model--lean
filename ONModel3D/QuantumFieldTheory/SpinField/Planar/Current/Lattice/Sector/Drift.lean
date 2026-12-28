module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Gain

/-!
# Translation invariance of the functional

A reading odd in each color loses more than one power of the radius. A
translation by a bounded multiple of the resolution gains one more
power, so the change is negligible against the square, because the
amplitude of the extremal sequence tends to infinity. Readings even in
one color do not pair with the source.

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
open Displacement.Report.Projection renaming turn → recolor
open scoped Topology

open Critical.Interaction hiding radius
open Scaling
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction QFTInfra.Foundation
open Stress (position)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Lattice.Bound (Base)
open Functional (Word)
open Moment.Sign (Crossed)
open Mesh.Grid (centered)
open Scaling.Collision (cell)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {m a b : ℕ}
  {η ρ g C : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

/-- A reading fixed by one color reflection does not pair with the source. -/
theorem ratio_fixed (hν : IsFreeBoundaryState betaChi ν) {X : Observable} (i : Fin 2)
    (hX : ∀ σ, X (recolor i σ) = X σ) (j : ℕ) : ratio ν a b r h (fun _ => X) j = 0 := by
  have hi : (∫ σ, X σ * far ν a b (r j) (h j) σ ∂ν.toMeasure) = 0 := by
    have h₁ := turn_free hν i fun σ => X σ * far ν a b (r j) (h j) σ
    simp only [hX, far_turn, mul_neg, integral_neg] at h₁
    linarith only [h₁]
  rw [ratio, hi, zero_div]

/-- The projection does not increase the mirror norm. -/
theorem project_mirror (hν : IsFreeBoundaryState betaChi ν) {X : Observable} {n s : ℕ}
    (hX : IsBoundedObservable X) (hs : DependsOn X (box n : Set Site)) (hn : n ≤ s) :
    mirror ν (project X) s ≤ mirror ν X s := by
  have hf (Y : Observable) (i : Fin 2) :
      mirror ν (fun σ => Y (recolor i σ)) s = mirror ν Y s :=
    congrArg Real.sqrt (turn_free hν i fun σ => Y σ * Y (σ ∘ axisReflection 2 (2 * s)))
  have hneg : mirror ν (fun σ => X (negate σ)) s = mirror ν X s :=
    (hf (fun σ => X (recolor 1 σ)) 0).trans (hf X 1)
  have hb := bounded_negate hX
  have hd : DependsOn (fun σ => X (negate σ)) (box n : Set Site) :=
    turn_depends (turn_depends hs 1) 0
  have hk : IsBoundedObservable (keep X) := (hX.add hb).smul _
  have hkd : DependsOn (keep X) (box n : Set Site) := by
    intro σ τ e
    simp only [keep, Pi.smul_apply, Pi.add_apply, Function.comp_apply, hs e,
      show X (negate σ) = X (negate τ) from hd e]
  have h₁ : mirror ν (keep X) s ≤ mirror ν X s := by
    have h := add_le hν ((inBox_bounded ν hX hs).enlarge hn) ((inBox_bounded ν hb hd).enlarge hn)
    rw [hneg] at h
    rw [keep, Shell.mirror_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    change 1 / 2 * mirror ν (X + fun σ => X (negate σ)) s ≤ _
    linarith only [h]
  have h₂ := Displacement.Fold.mirror_skew hν (⟨hk, hkd⟩ : Local n (keep X)) hn
  rw [project, Shell.mirror_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith only [h₁, h₂]

/-- Reflection positivity for one reading and the source. -/
theorem Extremal.pair_mirror (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    {j n : ℕ} (hj : 6 ≤ j) {X : Observable} (hX : IsBoundedObservable X)
    (hs : DependsOn X (box n : Set Site)) (hn : n ≤ h j) :
    |ratio ν a b r h (fun _ => X) j| ≤ mirror ν X (h j) / amount ν a b (r j) (h j) := by
  have hc := he.amount_pos j
  have hpl := ((project_local' hX hs).local ν).enlarge hn
  have h6 : 6 * r j ≤ h j := (Nat.mul_le_mul_right _ hj).trans (he.distant j)
  have hol : InBox ν (h j) (odds ν a b (r j)) := ((odds_test ν a b (r j)).local ν).enlarge h6
  have hpair (s : ℝ) (hs : |s| = 1) : s * (∫ σ, project X σ * far ν a b (r j) (h j) σ
      ∂ν.toMeasure) ≤ mirror ν (project X) (h j) * amount ν a b (r j) (h j) := by
    have h := Shell.mirror_pair_le hν (hpl.smul s).measurable (hpl.smul s).memLp
      (hpl.smul s).dependsOn hol.measurable hol.memLp hol.dependsOn le_rfl
    rw [Shell.mirror_smul, hs, one_mul] at h
    refine le_trans (le_of_eq ?_) h
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ => by
      simp only [Pi.smul_apply, smul_eq_mul, far, mul_assoc])
  have h₂ : |∫ σ, X σ * far ν a b (r j) (h j) σ ∂ν.toMeasure| ≤
      mirror ν X (h j) * amount ν a b (r j) (h j) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (project_mirror hν hX hs hn) hc.le)
    rw [← pairing_project hν hX, abs_le']
    exact ⟨by simpa using hpair 1 (by simp), by simpa using hpair (-1) (by simp)⟩
  rw [ratio, abs_div, abs_of_pos (pow_pos hc 2), div_le_div_iff₀ (pow_pos hc 2) hc]
  calc
    _ ≤ mirror ν X (h j) * amount ν a b (r j) (h j) * amount ν a b (r j) (h j) :=
      mul_le_mul_of_nonneg_right h₂ hc.le
    _ = _ := by ring

/-- A translation of a reading odd in both colors, at one index. -/
theorem Extremal.drift (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (ht : BoundedTwist) (hG : Gains ν g C) (hg : 1 ≤ g) (hC : 0 < C) (hρ : 0 ≤ ρ) (L : ℕ) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ j in atTop, ∀ X : Observable, IsBoundedObservable X →
      DependsOn X (box (extent ρ (r j)) : Set Site) → Crossed X → ∀ u ∈ box (L * r j),
        |ratio ν a b r h (fun _ => shift u X - X) j| ≤
          E * prediction X (extent ρ (r j)) / A j := by
  obtain ⟨D, hD, hm⟩ := Shell.mirror_bound_of_twist hν ht
  have hη := he.positive
  have hrate := rate_pos
  let q := ρ + 3
  have hq : 0 < q := by positivity
  let E := 3 * rate * (L + 1) * (D * (C * (36 * q))) / η
  have hE : 0 < E := by positivity
  have hext : Tendsto (fun j => extent ρ (r j)) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) he.radii
    have h₁ := Nat.le_ceil ((ρ + 1) * r j)
    have h₂ : (r j : ℝ) ≤ (ρ + 1) * r j :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
    have h₃ : r j ≤ ⌈(ρ + 1) * r j⌉₊ := by exact_mod_cast h₂.trans h₁
    exact h₃.trans (Nat.le_succ _)
  refine ⟨E, hE, ?_⟩
  filter_upwards [hext.eventually hG, eventually_ge_atTop (⌈36 * q⌉₊ + 16 * L + 16)]
    with j hj hjr X hX hs hcr u hu
  let t := extent ρ (r j)
  let H := h j
  have hrj := he.large j
  have hr₁ : 1 ≤ r j := by omega
  have hr₀ : (0 : ℝ) < r j := by exact_mod_cast hr₁
  have ht₁ : (t : ℝ) ≤ q * r j := extent_le hρ hr₁
  have ht₀ : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have hjh : j * r j ≤ H := he.distant j
  have h36 : 36 * t ≤ H := by
    have h₁ : 36 * q ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈36 * q⌉₊ ≤ j))
    have h₂ : (36 : ℝ) * t ≤ j * r j := by
      calc
        _ ≤ 36 * (q * r j) := mul_le_mul_of_nonneg_left ht₁ (by norm_num)
        _ = 36 * q * r j := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h₁ hr₀.le
    have h₃ : 36 * t ≤ j * r j := by exact_mod_cast h₂
    exact h₃.trans hjh
  have hLh : 8 * (L * r j) ≤ H := by
    refine le_trans ?_ hjh
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hH₀ : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hbox := inBox_bounded ν hX hs
  have hp := prediction_nonneg X t
  have hchange := change_le hν hbox (by omega : 8 * t ≤ H) hLh (by omega) hu
  have hhalf := hm (H / 18) (by omega) X hX.1 hbox.memLp
    (dependsOn_box_mono (by omega : t ≤ H / 18) hs) (H / 2) (by omega)
  have hmean : centered ν X = X := by
    funext σ
    change X σ - ∫ τ, X τ ∂ν.toMeasure = X σ
    rw [Moment.Colored.mean hν (hcr : Moment.Colored Moment.cross X), sub_zero]
  have hgain := hj X hX hs (.inr hcr) (H / 18) (by omega : t ≤ H / 18)
  rw [hmean] at hgain
  have hk₀ : (0 : ℝ) < ((H / 18 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < H / 18)
  have hle : ((t : ℝ) / ((H / 18 : ℕ) : ℝ)) ^ g ≤ 36 * q * (r j / H) := by
    have h₁ : (t : ℝ) / ((H / 18 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hk₀).mpr (by exact_mod_cast (by omega : t ≤ H / 18))
    refine (Real.rpow_le_rpow_of_exponent_ge (by positivity) h₁ hg).trans ?_
    rw [Real.rpow_one, div_le_iff₀ hk₀]
    have h₂ : (H : ℝ) ≤ 36 * ((H / 18 : ℕ) : ℝ) := by exact_mod_cast (by omega : H ≤ 36 * (H / 18))
    calc
      _ ≤ q * r j := ht₁
      _ = q * (r j / H) * H := by field_simp
      _ ≤ q * (r j / H) * (36 * ((H / 18 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by ring
  have hmir : mirror ν (shift u X - X) H ≤ 3 * rate * (L + 1) * (D * (C * (36 * q))) *
      ((r j : ℝ) / H) ^ 2 * prediction X t := by
    refine hchange.trans ?_
    calc
      _ ≤ 3 * rate * ((L * r j : ℕ) : ℝ) / H * (D * (C * (36 * q * (r j / H)) * prediction X t)) := by
        refine mul_le_mul_of_nonneg_left (hhalf.trans (mul_le_mul_of_nonneg_left
          (hgain.trans ?_) hD.le)) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hC.le) hp
      _ = 3 * rate * L * (D * (C * (36 * q))) * ((r j : ℝ) / H) ^ 2 * prediction X t := by
        push_cast
        ring
      _ ≤ _ := by
        gcongr
        linarith
  have hTs : DependsOn (shift u X - X) (box H : Set Site) := by
    have h₁ := ((⟨hX, hs⟩ : Local t X).translate hu).depends
    exact fun σ τ e => congrArg₂ (· - ·)
      (dependsOn_box_mono (by omega : t + L * r j ≤ H) h₁ e)
      (dependsOn_box_mono (by omega : t ≤ H) hs e)
  have hTb : IsBoundedObservable (shift u X - X) := by
    have h₁ : IsBoundedObservable (shift u X) := hX.translate u
    exact h₁.sub hX
  have hfin := he.pair_mirror hν (by omega : 6 ≤ j) hTb hTs le_rfl
  refine hfin.trans ?_
  have hj₀ : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hA : 0 < A j := hj₀.trans_le (he.amplitude j)
  have hex : A j * ((r j : ℝ) / H) ^ 2 * η < amount ν a b (r j) H := by
    have h := he.exceeds j
    unfold bound at h
    rwa [Real.rpow_two] at h
  rw [div_le_div_iff₀ (he.amount_pos j) hA]
  calc
    _ ≤ 3 * rate * (L + 1) * (D * (C * (36 * q))) * ((r j : ℝ) / H) ^ 2 * prediction X t * A j :=
      mul_le_mul_of_nonneg_right hmir hA.le
    _ = E * prediction X t * (A j * ((r j : ℝ) / H) ^ 2 * η) := by
      unfold E
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hex.le (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
