module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Clock.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock.Value
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Evaluate a stopped witness on the two tables. Each scan uses only disjoint observation regions up to its first success. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Gap.Arm (BondState)
open Rewire (probability)
open Scaling.Equator.Window.Ramp.Budget.Trial
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Shift (Pair)
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock (Witness Track Spins value int_diag int_prod)

namespace Clock

variable (β : Length.Band) {A B U V : Finset Site} {F G : Pair} {μ : Spatial.Law}
    {f g : Spins → ℝ}

private theorem left_sum (h : Witness U V F G) (μ : Spatial.Law)
    (S : Finset (BondState A)) (hg : Continuous g) :
    value μ F G (row β S) g = ∑ u ∈ S, value μ F G (kernel β u) g := by
  simp only [value,row,Finset.sum_mul,Finset.sum_add_distrib]
  rw [integral_finsetSum _ (fun u _ => int_diag μ h.slope.continuous (continuous_kernel β u) hg),
    integral_finsetSum _ (fun u _ => int_prod μ h.intercept.continuous (continuous_kernel β u) hg)]

private theorem right_sum (h : Witness U V F G) (μ : Spatial.Law)
    (hf : Continuous f) (T : Finset (BondState B)) :
    value μ F G f (row β T) = ∑ v ∈ T, value μ F G f (kernel β v) := by
  simp only [value,row,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib]
  rw [integral_finsetSum _ (fun v _ => int_diag μ h.slope.continuous hf (continuous_kernel β v)),
    integral_finsetSum _ (fun v _ => int_prod μ h.intercept.continuous hf (continuous_kernel β v))]

private theorem atom (h : Witness U V F G) (μ : Spatial.Law) (u : BondState A) (v : BondState B) :
    value μ F G (kernel β u) (kernel β v) = coupled β μ u v F + separate β μ u v G := by
  rw [separate_point β μ u v h.intercept.continuous]
  rfl

theorem cells (h : Witness U V F G) (μ : Spatial.Law)
    (S : Finset (BondState A)) (T : Finset (BondState B)) {E : ℝ}
    (he : ∀ u ∈ S, ∀ v ∈ T, coupled β μ u v F + separate β μ u v G ≤
      E * (probability β μ u * probability β μ v)) :
    value μ F G (row β S) (row β T) ≤ E * (mass β μ S * mass β μ T) := by
  rw [left_sum β h μ S (row_continuous β T),mass,mass,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [right_sum β h μ (continuous_kernel β u),Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun v hv => (atom β h μ u v).trans_le (he u hu v hv)

variable {l : ℕ} {D : ℝ} {L : Track U} {R : Track V}

theorem scan_right (h : Witness U V F G)
    (hcell : ∀ i j : ℕ, i+j < l →
      value μ F G (row β (L.hit i)) (row β (R.hit j)) ≤ D)
    (hend : ∀ i j : ℕ, i+j = l →
      value μ F G (row β (L.hit i)) (row β (R.live j)) ≤ D)
    (i j d : ℕ) (hd : i+j+d = l) :
    value μ F G (row β (L.hit i)) (row β (R.live j)) ≤ ((d:ℝ)+1)*D := by
  induction d generalizing j with
  | zero => simpa using hend i j hd
  | succ d ih =>
    rw [split β R j,h.add_right μ (row_continuous β _) (row_continuous β _) (row_continuous β _)]
    refine (add_le_add (ih (j+1) (by omega)) (hcell i j (by omega))).trans_eq ?_
    push_cast
    ring

theorem scan_left (h : Witness U V F G)
    (hD : 0 ≤ D)
    (hcell : ∀ i j : ℕ, i+j < l →
      value μ F G (row β (L.hit i)) (row β (R.hit j)) ≤ D)
    (hend : ∀ i j : ℕ, i+j = l →
      value μ F G (row β (L.hit i)) (row β (R.live j)) ≤ D)
    (hlast : value μ F G (row β (L.live l)) (row β (R.live 0)) ≤ D)
    (i d : ℕ) (hd : i+d = l) :
    value μ F G (row β (L.live i)) (row β (R.live 0)) ≤ ((d:ℝ)+1)^2*D := by
  induction d generalizing i with
  | zero =>
    rw [Nat.add_zero] at hd
    subst i
    simpa only [Nat.cast_zero,zero_add,one_pow,one_mul] using hlast
  | succ d ih =>
    rw [split β L i,h.add_left μ (row_continuous β _) (row_continuous β _) (row_continuous β _)]
    refine (add_le_add (ih (i+1) (by omega))
      (scan_right β h hcell hend i 0 (d+1) (by omega))).trans ?_
    push_cast
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hD,hD]

theorem stop (h : Witness U V F G)
    (hD : 0 ≤ D)
    (hcell : ∀ i j : ℕ, i+j < l →
      value μ F G (row β (L.hit i)) (row β (R.hit j)) ≤ D)
    (hend : ∀ i j : ℕ, i+j = l →
      value μ F G (row β (L.hit i)) (row β (R.live j)) ≤ D)
    (hlast : value μ F G (row β (L.live l)) (row β (R.live 0)) ≤ D) :
    (∫ σ, F σ σ ∂μ.toMeasure) + (∫ σ, ∫ τ, G σ τ ∂μ.toMeasure ∂μ.toMeasure) ≤
      ((l:ℝ)+1)^2*D := by
  have hb := scan_left β h hD hcell hend hlast 0 l (Nat.zero_add _)
  rwa [Track.live,Track.live,row_all,row_all,h.initial] at hb

end Clock

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity
end
