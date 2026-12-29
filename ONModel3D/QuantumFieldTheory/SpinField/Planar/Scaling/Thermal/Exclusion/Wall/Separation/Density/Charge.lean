module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Slab
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Square
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Wall

/-! Pay simultaneously for every choice of translation of a fixed
number of separated boxes. The boxes can be on either side of the
reflecting plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (reflected free_at_chi)
open PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Shell.Slide

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {P : ι → Pair} {D : ι → Set Site}
    {B C : ℝ} {i k : Fin 3} {a b d e : ι → ℤ} {q : ℕ}

open Stress.Fixed (prediction prediction_nonneg)
open Stress.Fixed.Construction Stress.Fixed.Construction.Transfer
open QFTInfra.LatticeMaximalCorrelation (Normal shift)

variable {r m : ℕ} {x y : Site} {X Y : Reading} {c : ℤ}

def AtSite (r : ℕ) (B : ℝ) (x : Site) (X : Reading) : Prop :=
  ∃ A : Reading, IsBoundedObservable A ∧ DependsOn A (box r : Set Site) ∧
    prediction A r ≤ B ∧ X = shift x A

def Price (m r : ℕ) (B C : ℝ) : Prop :=
  ∀ (k : Fin 3) (c : ℤ) (x : Fin m → Site) (Y : Fin m → Reading),
    (∀ j, IsBoundedObservable (Y j) ∧ DependsOn (Y j) (box r : Set Site) ∧
      prediction (Y j) r ≤ B) →
    Apart x r →
    ((∀ j, x j k + 32*r ≤ c) ∨ (∀ j, c + 32*r ≤ x j k)) →
    pair (freeState betaChi) k c (group Y x Finset.univ) (group Y x Finset.univ) ≤ C

theorem apart_axis (h : x k + 16*r < y k) :
    16 * (r:ℝ) < dist x y := by
  have hh := (Normal.axis k).bound (x - y)
  rw [map_sub, Normal.axis_ht, Normal.axis_ht, dist_zero_right, ← dist_eq_norm, abs_le] at hh
  have h₀ : 32 * (r:ℤ) < -(2*x k - 2*y k) := by omega
  have h₁ : 32 * (r:ℝ) < -((2*x k - 2*y k : ℤ) : ℝ) := by exact_mod_cast h₀
  linarith only [h₁,hh.1]

private theorem copies {x : Fin m → Site} (hr : 0 < r) (ha : Apart x r)
    (hh : (∀ j, x j k + 32*r ≤ c) ∨ (∀ j, c + 32*r ≤ x j k)) :
    Apart (pack (doubled (Normal.axis k) (2*c) x Finset.univ)) r := by
  let S := (Finset.univ : Finset (Fin m))
  let u := Normal.axis k
  have hcross (j b : Fin m) : 16 * (r : ℝ) < dist (x j) (u.mirror (2*c) (x b)) := by
    rcases hh with hh | hh
    · apply apart_axis (k := k)
      rw [show u = Normal.axis k from rfl,Normal.axis_mirror,
        QFTInfra.LatticeMaximalCorrelation.axisReflection,Function.update_self]
      have := hh j
      have := hh b
      omega
    · rw [dist_comm]
      apply apart_axis (k := k)
      rw [show u = Normal.axis k from rfl,Normal.axis_mirror,
        QFTInfra.LatticeMaximalCorrelation.axisReflection,Function.update_self]
      have := hh j
      have := hh b
      omega
  have hu : Pairwise fun a b : S ⊕ S =>
      16 * (r:ℝ) < dist (doubled u (2*c) x S a) (doubled u (2*c) x S b) := by
    rintro (a|a) (b|b) hab
    · exact ha (fun he => hab (congrArg Sum.inl (Subtype.ext he)))
    · exact hcross a b
    · rw [dist_comm]
      exact hcross b a
    · change _ < dist (u.mirror (2*c) (x a)) (u.mirror (2*c) (x b))
      rw [(u.mirror_isometry _).dist_eq]
      exact ha (fun he => hab (congrArg Sum.inr (Subtype.ext he)))
  exact fun _ _ h => hu fun e => h ((Fintype.equivFin (S ⊕ S)).symm.injective e)

theorem price (ht : Current.BoundedTwist) (m : ℕ) (hb : 0 < B) :
    ∃ C > (0:ℝ), ∀ᶠ r in atTop, Price m r B C := by
  let S := (Finset.univ : Finset (Fin m))
  let N := Fintype.card (S ⊕ S)
  obtain ⟨C,hc,hw⟩ := wall_of_twist free_at_chi ht N
  refine ⟨C * ∏ _i : Fin N, B,mul_pos hc (Finset.prod_pos fun _ _ => hb),?_⟩
  filter_upwards [hw,eventually_gt_atTop 0] with r hw' hr k c x Y hy ha hh
  let u := Normal.axis k
  have hp := copies hr ha hh
  change reflect u (freeState betaChi).toMeasure (2*c) (group Y x S) (group Y x S) ≤ _
  rw [reflect_group]
  let e := (Fintype.equivFin (S ⊕ S)).symm
  have he := doubled_estimate (E := fun _ => B) (fun j => (hy j).1)
    (fun j => (hy j).2.1) (fun j => (hy j).2.2) u S
  have hu := (hw' _ hp).estimate (X := pack (doubledReading u Y S)) free_at_chi hr hp
    (fun j => (he (e j)).1) (fun j => (he (e j)).2.1)
  refine (le_abs_self _).trans (hu.trans (mul_le_mul_of_nonneg_left ?_ hc.le))
  refine Finset.prod_le_prod₀ (fun _ _ => prediction_nonneg ..) fun j _ => ?_
  refine (he (e j)).2.2.trans ?_
  cases e j <;> exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
