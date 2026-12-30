module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Cube.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Cost
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Result

/-! The scalar reading of a grid is controlled in every row and in every free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Grid

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Grid

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

attribute [instance] Plan.meas Plan.finite

variable {ν : Law} {r : ℕ} {a B D K ℓ M : ℝ} {P : Plan}

theorem Plan.Valid.controlled (h : (Plan.Valid β P) ν M a B D r)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hK : 0 ≤ K) (hℓ : 0 < ℓ)
    (c : Part) : Controlled β ν r
      (K * ℓ⁻¹ ^ 3 * (2 * cost a B M P.I (signalMoment a B))) (P.scalars ν ℓ M K c) := by
  obtain ⟨L, hL⟩ := h.bounded
  have hc (ω) := (h.regular ω).controlled_root ha hB hM (hL ω) c
  have hs := cost_nonneg ha hB hM P.I (signalMoment_pos ha hB).le
  have hb (ω σ) : |centered ν (root ν M c (P.data ω)) σ| ≤
      cost a B M P.I (L ^ 12) + cost a B M P.I (signalMoment a B) :=
    (abs_sub _ _).trans (add_le_add ((h.regular ω).root_le ha hB hM (hL ω) c σ)
      (hc ω).abs_mean)
  have he := Controlled.average P.law (by positivity : 0 ≤ 2 * cost a B M P.I (signalMoment a B))
    (fun ω => (hc ω).center) (h.measurable.centered ν c) hb
  exact he.mul_le (le_of_eq (abs_of_nonneg (by positivity : 0 ≤ K * ℓ⁻¹ ^ 3)))

end

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {ν : Law} {a B D K ℓ M : ℝ} {P : Plan} {r : ℕ}

private theorem simplify_cost (h : (Plan.Valid β P) ν M a B D r) (ha : 0 < a) (hB : 1 ≤ B)
    (hK : 0 < K) (hℓ : 0 < ℓ) (hM : 1 ≤ M) :
    K * ℓ⁻¹ ^ 3 * (2 * cost a B M P.I (signalMoment a B)) ≤
      localPrice a B D K * ℓ⁻¹ ^ 3 * M ^ 24 / 96 := by
  have hh := pow_le_pow_left₀ (dimension_pos P.I).le h.channels 7
  have hs := scorePrice_pos ha hB
  have ht := signalMoment_pos ha hB
  have hu := noiseMoment_nonneg
  unfold cost factor localPrice
  have hp := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ K * ℓ⁻¹ ^ 3 * 2 * scorePrice a B * M ^ 3 * 5 ^ 3 *
      (1 + signalMoment a B + noiseMoment))
  exact le_trans (le_of_eq (by ring)) (le_trans hp (le_of_eq (by ring)))

end

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {ν μ : Law} {r k : ℕ} {X : Observable} {B ℓ M : ℝ}

theorem Controlled.lp2 (h : Controlled β ν r B X) (hμ : Input β ν r μ) :
    MemLp X 2 μ.toMeasure ∧ lpNorm X 2 μ.toMeasure ≤ B := by
  have hm := h.bounded.1.aestronglyMeasurable (μ := μ.toMeasure)
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr ((bounded_sq h.bounded).integrable μ), ?_⟩
  have he := Real.sqrt_le_iff.mpr ⟨h.nonneg, h.moment μ hμ⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm]
  rw [Real.sqrt_eq_rpow] at he
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs, one_div] using! he

theorem Controlled.inBox (h : Controlled β ν r B X) : Displacement.InBox ν r X :=
  ⟨h.bounded.1, (h.lp2 (Or.inl rfl)).1, h.support⟩

theorem Net.scalars_controlled (W : Window) (H : Marks) (hν : Row β ν)
    (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M) (c : Part) :
    Controlled β ν (Net.reach ℓ M) (Net.bound W k * ℓ⁻¹ ^ 3 * M ^ 24)
      ((Net.plan W ν H k ℓ M).scalars ν ℓ M ((k : ℝ)^3) c) := by
  have h := Net.valid_plan W H hν hk hℓ hM
  have ha := Signal.rate_pos (Net.variancePrice W k)
  have hB : 1 ≤ max (2 : ℝ) (Net.variancePrice W k) :=
    (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  have hK : 0 < (k : ℝ)^3 := by positivity
  have ht : 0 < ℓ := by positivity
  have hP := Net.bound_pos W hk
  refine (h.controlled ha hB hM hK.le ht c).mono
    ((simplify_cost h ha hB hK ht hM).trans ?_)
  exact div_le_self (by positivity : 0 ≤ Net.bound W k * ℓ⁻¹ ^ 3 * M ^ 24) (by norm_num)

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Grid
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

variable {ν : Grid.Law} {r s : ℕ} {X Y : Observable} {B : ℝ}

theorem widen_control (h : Grid.Controlled β ν r B X) (hr : r ≤ s) :
    Grid.Controlled β ν s B X := by
  refine ⟨h.nonneg, h.bounded, dependsOn_box_mono hr h.support, fun μ hμ => h.moment μ ?_⟩
  rcases hμ with hμ | ⟨k,hk,rfl⟩
  · exact Or.inl hμ
  · exact Or.inr ⟨k,hr.trans hk,rfl⟩

theorem sub_control (hx : Grid.Controlled β ν r B X) (hy : Grid.Controlled β ν r B Y) :
    Grid.Controlled β ν r (2 * B) (X - Y) := by
  let F : Bool → Observable := fun b => if b then X else fun σ => (-1 : ℝ) * Y σ
  have hF : ∀ b, Grid.Controlled β ν r B (F b) := by
    rintro (_ | _)
    · simpa only [abs_neg, abs_one, one_mul,F,Bool.false_eq_true,ite_false] using hy.mul (-1)
    · exact hx
  have hs := Grid.Controlled.sum F hx.nonneg hF
  simp only [Fintype.card_bool,Nat.cast_ofNat,Fintype.sum_bool,F,ite_true,
    Bool.false_eq_true,ite_false,neg_one_mul,← sub_eq_add_neg] at hs
  exact hs

end

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

namespace Nets
open Stress.Fixed.Construction.Mesh.Root.Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ}
    {L M D q a B : ℝ}

theorem scalar_control (hν : Row β ν) (p : Part) (b : Bool)
    (hr : N.reach ≤ r) (hL : 1 ≤ L) (hle : L ≤ N.depth b) (hM : N.depth b ≤ 4 * M) :
    Grid.Controlled β ν r (Grid.Net.bound W N.k * (N.length b)⁻¹ ^ 3 * (4 * M) ^ 24)
      (N.scalar W ν p b L) := by
  have hs := Grid.Net.scalars_controlled W (Grid.heights N.k N.D)
    hν N.hk (N.length_four b) hL p
  have hp := N.length_pos b
  have hb := Grid.Net.bound_pos W N.hk
  have hR : Grid.Net.reach (N.length b) L ≤ r := by
    apply le_trans _ hr
    rw [← N.reach_eq b]
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left hle (by positivity))
  exact (widen_control hs hR).mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hL) (hle.trans hM) 24) (by positivity))

end Nets

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root
end
