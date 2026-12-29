module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Design
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Returns
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Annulus.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Gap.Report (window)
open Equator.Rigid (axialUnit)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {R : Spacing} {C ρ : ℝ} {D : ℕ}

/-- A fixed exterior sphere is sufficient. Neither the multiplier
nor the threshold depends on the number of test windows. -/
def Beyond (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (R : Spacing) (ρ C : ℝ) : Prop :=
  ∀ (r : ℕ → ℕ), Tendsto r atTop atTop →
    Tendsto (fun i => law ν S (probeUnit ν S p) (sampleMesh R (r i))) atTop (𝓝 Q) →
    ∀ (X : ∀ i, Wall.Test (r i)) (M : ℝ), 0 ≤ M →
      (∀ᶠ i in atTop, prediction (X i).val (r i) ≤ M) →
      Polynomial hν S (sampleMesh R ∘ r) (fun i => (X i).val) Q (ρ*R.val) (C*M)

theorem middle (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hD : 1 ≤ D) (hρ : ρ < 256*(D:ℝ)) (hR : 384*(64*(D:ℝ)*R.val) < 1/4)
    (hC : 0 ≤ C) (h : Beyond hν S p Q R ρ C) : Middle ν S p Q R (2*C) := by
  intro r hr hl
  let t := fun i => D * r i
  let s := fun i => 64 * t i
  let N := fun i => 384 * s i
  let a := sampleMesh R ∘ r
  let T := 64 * (D:ℝ) * R.val
  have hrd (i : ℕ) : r i ≤ t i := Nat.le_mul_of_pos_left _ hD
  have ht : Tendsto t atTop atTop := tendsto_atTop_mono hrd hr
  have hs : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left (t i) (by decide : 0 < 64)) ht
  have hscale : ∀ᶠ i in atTop, (a i).val * (s i : ℝ) = T := by
    filter_upwards [hr.eventually_gt_atTop 0] with i hi
    simp only [a,Function.comp_apply,sampleMesh_val R hi,s,t,Nat.cast_mul,Nat.cast_ofNat,T]
    rw [← mul_assoc (64:ℝ),mul_comm ((64:ℝ)*D),← mul_assoc,div_mul_cancel₀ _
      (Nat.cast_pos.mpr hi).ne',mul_comm]
  have hpos : 0 < R.val := R.property
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hT : 0 < T := by unfold T; positivity
  have hlo : R.val < 384*T := by
    unfold T
    linarith only [hpos,mul_le_mul_of_nonneg_right hD' hpos.le]
  refine ⟨N,384*T,hlo,hR,tendsto_const_nhds.congr' ?_,?_⟩
  · filter_upwards [hscale] with i hi
    change 384*T = (a i).val * ((384 * s i : ℕ) : ℝ)
    rw [Nat.cast_mul,Nat.cast_ofNat,← hi,mul_left_comm]
  intro X M hM hx
  obtain ⟨K,hK,hk⟩ := Construction.predictionComparison Current.bounded_twist
  obtain ⟨m,d,u,hu,hm⟩ := Match.matched hν
  let A := fun j i => (d j).coeff ν (s i) (u j (s i))
  rw [mul_assoc]
  refine Annulus.signed_of_twist (noise := Match.Noise.gaussian) (a := A)
    hν Current.bounded_twist ht (mul_nonneg zero_le_two (mul_nonneg hC hM))
    (mul_nonneg hK.le hM) ?_ ?_ ?_ ?_
  · filter_upwards [ht.eventually_gt_atTop 0] with i hi
    unfold N s
    omega
  · filter_upwards [hx,hr.eventually hk] with i hi hki
    exact ⟨(X i).property.1,dependsOn_box_mono (hrd i) (X i).property.2,
      (hki _ (X i).property.1 (X i).property.2 _ (hrd i)).trans
        (mul_le_mul_of_nonneg_left hi hK.le)⟩
  · exact fun δ hδ => (hm δ hδ).mono fun _ hj => hs.eventually hj
  intro j
  have hmarg : ρ*R.val < 4*T := by
    unfold T
    linarith only [mul_lt_mul_of_pos_right hρ hpos]
  have hs' : ∀ᶠ i in atTop, 8 * r i ≤ s i :=
    .of_forall fun i => Nat.mul_le_mul (by decide : 8 ≤ 64) (hrd i)
  exact design hν hS hp ((vanishing R).comp hr) hl hr X hx hs' hT hscale
    hmarg (mul_nonneg hC hM) (h r hr hl X M hM hx) (d j)
    (fun i => hu j (s i)) Match.Noise.gaussian_ac

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal
end
