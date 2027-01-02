module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Gate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The product of inverse nearest-neighbor distances dominates mixed words uniformly. It includes every collision on the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric StatisticalMechanics
open Equator.Rigid (axialUnit axialUnit_exact normalizedKernel normalizedLaw Measured Growth)
open Thermal.Dose (arm)
open Stress.Fixed.Construction.Visible.Endpoint (face face_bound face_depends face_continuous
  hole hole_subset)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable integral_gibbsAverage_mul coordinate_bounded)
open Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open NonGaussian.Threshold (axial axial_pos)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : Collision.State} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {ρ R Δ : ℝ} {n : ℕ}
    {O : Set (Point 2)} {Y : Field 2 → ℝ} {a b : Spacing} {u : Site} {d : Fin 2}

open Stress.Fixed.Construction (dist_position_le)
open Letter.Period.Magnetic.Packing (distance nearest_le nearest_le_one nearest_link)
open Collision (cell rounded_dist)
variable {x : Config 2 n} {e : ℝ}

open Network.Eliminate.Origin.Cap.Traction.Window (wordAt)
variable {hν : IsFreeBoundaryState betaChi ν} {U : Set (Point 2)} {X Z : Observable}
    {M K : ℝ} {l : Fin n → Fin 2}

def majorant (x : Config 2 n) : ℝ := ∏ i, (Letter.Period.Magnetic.Packing.distance x i)⁻¹

theorem word_price (hν : IsFreeBoundaryState betaChi ν) (he : 0 < e) (he' : e ≤ 1/16)
    (ho : Away e U O) (hM : 0 ≤ M) :
    ∃ C ≥ (0:ℝ), ∀ (a : Spacing), a.val ≤ 1 → ∀ x : Config 2 n, Function.Injective x →
      (∀ i, position a (Collision.cell a (x i)) ∈ O) →
      ∀ X, Spectator.Local ν (position a ⁻¹' U) X M → ∀ l : Fin n → Fin 2,
        |wordAt hν a X l (Collision.cell a ∘ x)| ≤ C * majorant x := by
  obtain ⟨K,hK,hk⟩ := uniform hν
  refine ⟨M*(K/e)^n,by positivity,?_⟩
  intro a ha x hx hs X hX l
  obtain ⟨Z,hz,hb⟩ := hX
  rw [replace_word hν he he' ho hx hs hz]
  let Y := fun σ : Ω => Z σ * ∏ i, (axialUnit hν a).val *
    shade (radiusAt a e x i) (Collision.cell a (x i)) (l i) σ
  have hh (σ) : ‖Y σ‖ ≤ M * (K / e)^n * majorant x := by
    dsimp only [Y]
    rw [Real.norm_eq_abs,abs_mul,Finset.abs_prod,mul_assoc]
    refine mul_le_mul (hb σ) ?_ (Finset.prod_nonneg fun i _ => abs_nonneg _) hM
    calc
      _ ≤ ∏ i, K / (e * Letter.Period.Magnetic.Packing.distance x i) := Finset.prod_le_prod₀
        (fun i _ => abs_nonneg _) fun i _ => hk a ha _
          ⟨mul_pos he (nearest_pos hx i),
            (mul_le_of_le_one_right he.le (nearest_step i)).trans (by linarith only [he'])⟩ _ _ _
      _ = (K / e)^n * majorant x := by
        simp only [majorant,div_eq_mul_inv,mul_inv,← mul_assoc,Finset.prod_mul_distrib,
          Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
  have ht := norm_integral_le_of_norm_le_const (μ := ν.toMeasure) (f := Y) (.of_forall hh)
  rw [Real.norm_eq_abs,probReal_univ,mul_one] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed
end
