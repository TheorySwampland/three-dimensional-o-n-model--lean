module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Residence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit.Annulus
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.First
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read the occupation law in the infinite row at the graph temperature.
Only the separated numerator and the total occupation mass enter the argument. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band in_band)
open NonGaussian (twoPoint)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Occupation
open Equator.Window.Bridge.Mesh (price_change sparse_law)
open NonGaussian.NearLeg (Scale MarkedLaw)
open NonGaussian.Encounter (cube)
open NonGaussian.Relative (clock)

variable {m L R : ℕ} {U ρ θ C H Q B : ℝ} {o : Site}
    {Λ S : Finset Site} {β : Band}

theorem marked (hm : Odd m) (a b : ↥Λ)
    {f : Site → ↥Λ} (hf : ∀ z ∈ S, (f z).val = z)
    (hB : 0 ≤ B) (hg : twoPoint (XY.freeState β) (b.val-a.val) ≤ B)
    (hd : ∀ l : ℕ, 1 ≤ l → l ≤ R → SeparatedCharge (XY.freeState β) a.val b.val S m l
      (B * ((l:ℝ)^(-ρ))^m)) :
    MarkedLaw (NonGaussian.Bridge.Occupation.law (freeGraph (in_band β.property).1.le Λ) a b) (clock f).w S m R ρ B := by
  refine ⟨fun _ _ => time_measurable _, fun _ _ => time_bound _, ?_, ?_⟩
  · intro x _
    refine le_trans (integral_mono_of_nonneg
      (.of_forall fun t => pow_nonneg (time_bound (f x) t).1 m)
      (integrable_const (1:ℝ)) (.of_forall fun t =>
        pow_le_one₀ (time_bound (f x) t).1 (time_bound (f x) t).2)) ?_
    rw [integral_const,smul_eq_mul,mul_one,total_real]
    exact (Length.Arrival.response_le (in_band β.property).1.le le_rfl a b).trans hg
  intro l hl hl' t ht ht'
  refine Length.Ratio.Window.odd_upper (in_band β.property).1.le a b (fun i => f (t i)) hm (fun i => ?_) ?_ (by positivity) (hd l hl hl')
  · rw [hf (t i) (ht i)]
    exact ht i
  intro i j hij
  rw [hf _ (ht i),hf _ (ht j)]
  exact ht' hij

theorem residence (s : Scale m (ρ+3*θ) L C)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) (hm : Odd m) (hR : 0 < R) (hS : S ⊆ cube o (3*R))
    (a b : ↥Λ) {f : Site → ↥Λ} (hf : ∀ z ∈ S, (f z).val = z)
    (hH : 0 ≤ H) (h₁ : 1 ≤ Q * ((R:ℝ)^ρ * U)^m) (hg : twoPoint (XY.freeState β) (b.val-a.val) ≤ H)
    (hd : ∀ l : ℕ, 1 ≤ l → l ≤ R → SeparatedCharge (XY.freeState β) a.val b.val S m l
      (Q * ((R:ℝ)^ρ * U)^m * ((l:ℝ)^(-ρ))^m * H)) :
    (clock f).power (NonGaussian.Bridge.Occupation.law (freeGraph (in_band β.property).1.le Λ) a b) S m ≤
      C * (L:ℝ)^((3-(ρ+3*θ))*m) * Q * H *
        (((S.card:ℝ)/R^3)^θ * ((R:ℝ)^3*U))^m := by
  have hb := (zero_le_one.trans h₁)
  have hh := mul_nonneg hb hH
  have he := marked (R := R) (ρ := ρ) (β := β) hm a b hf hh
    (hg.trans (le_mul_of_one_le_left hH h₁)) (fun l hl hl' => by
      rw [mul_right_comm _ H]
      exact hd l hl hl')
  exact (sparse_law s hm.pos hh he ht ht' hR hS).trans_eq
    (price_change (Nat.cast_pos.mpr hR) (Nat.cast_nonneg _) _ _ _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh
