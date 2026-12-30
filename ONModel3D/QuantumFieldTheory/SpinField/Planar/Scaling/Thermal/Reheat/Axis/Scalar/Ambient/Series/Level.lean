module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Step
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Substitute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Series.Wall

/-! Bound the reflected increment pairing by two separate updates outside the opposite reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Series

section

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Root.Gaussian (Design)
open Root.Gaussian.Design (fraction fraction_pos fraction_le heightBound)
open Contact (innerRadius)
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {K : Set (FieldLaw 2)}
    {δ ρ H B : ℝ} {d : Design} {j : ℕ}

open Stress.Fixed Stress.Fixed.Construction
open Contact (project project_continuous project_depends)
open Surface.Plane (shift_preserves)
local notation "Ω" => SpinConfiguration 2

variable (b : Length.Band) {r : ℕ} {u : Site} {X Y : Observable}

private theorem update (hu : 2*(r:ℤ)+1 < |u 0|) (hx : Continuous X) (hy : Continuous Y)
    (hs : DependsOn Y (box (r+1) : Set Site)) :
    (∫ σ, X σ * Y (shift u σ) ∂(XY.freeState b).toMeasure) =
      ∫ σ, project b (box r) X σ * Y (shift u σ) ∂(XY.freeState b).toMeasure := by
  have ht : Continuous (shift (N := 2) u) := continuous_pi fun _ => continuous_apply _
  refine Contact.integral_update_mul (XY.freeState_gibbs b) (box r) hx (hy.comp ht) ?_
  intro σ η
  apply hs
  intro x hx
  have hn : u + x ∉ box r := by
    intro h
    have h₁ := Displacement.coord_le hx 0
    have h₂ := Displacement.coord_le h 0
    simp only [Pi.add_apply] at h₂
    apply hu.not_ge
    rw [abs_le]
    omega
  change fillRegion (box r) σ η (u+x) = σ (u+x)
  rw [fillRegion,dite_eq_right hn]

private theorem exchange (u : Site) (hx : Continuous X) (hy : Continuous Y) :
    (∫ σ, X σ * Y (shift u σ) ∂(XY.freeState b).toMeasure) =
      ∫ σ, Y σ * X (shift (-u) σ) ∂(XY.freeState b).toMeasure := by
  have ht : Continuous (shift (N := 2) u) := continuous_pi fun _ => continuous_apply _
  have he := Construction.Transfer.invariant (shift_preserves b (-u)) (hx.mul (hy.comp ht)).measurable
  refine he.symm.trans (integral_congr_ae (.of_forall fun σ => ?_))
  have h₀ : shift u (shift (-u) σ) = σ := by
    funext i
    simp [shift,← add_assoc]
  dsimp only [Function.comp_apply,Pi.mul_apply]
  rw [h₀,mul_comm]

/-- Resample the two disjoint boxes before using Cauchy–Schwarz. -/
theorem pair_bound (hu : 2*(r:ℤ)+1 < |u 0|) (hx : Continuous X)
    (hs : DependsOn X (box r : Set Site)) :
    |∫ σ, X σ * X (shift u σ) ∂(XY.freeState b).toMeasure| ≤
      lpNorm (project b (box r) X) 2 (XY.freeState b).toMeasure ^ 2 := by
  let P := project b (box r) X
  have hp := project_continuous b (box r) hx
  have hps : DependsOn P (box (r+1) : Set Site) := (project_depends b (box r) hx hs).mono
    (Finset.coe_subset.mpr (Activation.neighborhood_box r))
  have hn : 2*(r:ℤ)+1 < |(-u) 0| := by simpa only [Pi.neg_apply,abs_neg] using hu
  rw [update b hu hx hx (hs.mono (Finset.coe_subset.mpr (Cut.box_subset (Nat.le_succ r)))),
    exchange b u hp hx,update b hn hx hp hps,Design.square_eq hp]
  have ht : Continuous (shift (N := 2) (-u)) := continuous_pi fun _ => continuous_apply _
  have he := Construction.Transfer.invariant (shift_preserves b (-u)) (hp.pow 2).measurable
  apply le_of_sq_le_sq _ (integral_nonneg fun _ => sq_nonneg _)
  rw [sq_abs]
  exact (FixedCenter.Large.Cylinder.sq_integral_mul_le
    (ρ := (XY.freeState b).toMeasure) hp (hp.comp ht)).trans_eq
      ((congrArg (_ * ·) he).trans (sq _).symm)

end

section

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Root.Gaussian (Design)
open Root.Gaussian.Design (fraction fraction_pos fraction_le heightBound)
open Contact (innerRadius)
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {K : Set (FieldLaw 2)}
    {δ ρ H B : ℝ} {d : Design} {j : ℕ}

open Stress.Fixed
open Stress (position)
open QFTInfra.Foundation (Point)

variable {a z : ℕ → Spacing} {b : ℕ → Length.Band}

def increment (d : Design) (b : Length.Band) (a : Spacing) (j : ℕ) (i t : Fin 3) : Observable :=
  d.column b a (j+1) i t - d.column b a j i t

theorem increment_continuous (d : Design) (b : Length.Band) (a : Spacing) (j : ℕ) (i t : Fin 3) :
    Continuous (increment d b a j i t) :=
  (d.column_continuous _ _ _ _ _).sub (d.column_continuous _ _ _ _ _)

theorem outside {v : ℕ → Site} (hρ : 0 < ρ) (ha : Vanishing a)
    (hv : Tendsto (fun k => position (a k) (v k)) atTop (𝓝 (Pi.single 0 (2*ρ) : Point 2))) :
    ∀ᶠ k in atTop, 2 * (innerRadius (a k) ρ : ℤ) + 1 < |v k 0| := by
  have h₀ := (tendsto_pi_nhds.mp hv 0)
  rw [Pi.single_eq_same] at h₀
  filter_upwards [h₀.eventually_const_lt (show ρ < 2*ρ by linarith only [hρ]),
    ha.eventually_le_const (show 0 < ρ/2 by positivity)] with k hk hk'
  have h : 0 < (a k).val := (a k).property
  have hden : 0 < 8 * (a k).val := mul_pos (by norm_num) h
  have hL : (innerRadius (a k) ρ : ℝ) ≤ ρ / (8 * (a k).val) := Nat.floor_le (div_nonneg hρ.le hden.le)
  have hm := (le_div_iff₀ hden).mp hL
  change ρ < (a k).val * (v k 0:ℝ) at hk
  have hu : 2 * (innerRadius (a k) ρ:ℝ) + 1 < (v k 0:ℝ) := by
    rw [← mul_lt_mul_iff_right₀ h]
    linarith only [hk,hk',hm,hρ]
  exact lt_of_lt_of_le (by exact_mod_cast hu) (le_abs_self _)

/-- The ordinary two-point function of the increment has a summable square root. -/
theorem level_pair (_hB : 1 ≤ B) (h : WallSeries d S K B δ) :
    ∀ᶠ j in atTop, ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 → 8 * fraction j ^ (δ/4) ≤ ρ →
    Q ∈ K → Realization S b a z Q → ∀ v : ℕ → Site,
      Tendsto (fun k => position (a k) (v k)) atTop (𝓝 (Pi.single 0 (2*ρ) : Point 2)) →
      ∀ᶠ k in atTop, ∀ i t,
        let X := increment d (b k) (a k) j i t
        |∫ σ, X σ * X (shift (v k) σ) ∂(XY.freeState (b k)).toMeasure| ≤ price B δ ρ j ^ 2 := by
  filter_upwards [h] with j hj ρ hρ hu hs hQ hr v hv
  filter_upwards [outside hρ hr.fine hv,hj hρ hu hs Q hQ b a z hr] with k hk ⟨hL,hb⟩ i t
  dsimp only
  refine (pair_bound (b k) hk (increment_continuous d (b k) (a k) j i t) ?_).trans ?_
  · exact (d.pair_support _ _ _ _ _).mono
      (Finset.coe_subset.mpr (Cut.box_subset (by omega)))
  exact pow_le_pow_left₀ lpNorm_nonneg (hb i t) 2

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Series
end
