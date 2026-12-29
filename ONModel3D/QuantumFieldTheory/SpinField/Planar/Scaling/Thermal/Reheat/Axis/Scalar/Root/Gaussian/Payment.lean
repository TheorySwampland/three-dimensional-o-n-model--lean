module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Telescope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Limit

/-! Fixed-index differences suffice to bound the thermal prediction.
The starting mesh is chosen before the law. The lattice threshold
for each finite sum can depend on the realization and both indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Forecast (domain)
open Contact (project innerRadius)

variable {S : LatticeFamily} {K : Set (FieldLaw 2)} (d : Design)

def gap (b : Length.Band) (a : Spacing) (j : ℕ) (e : ℝ) : Prop :=
  ∀ i t, lpNorm (project b (domain a) (d.step b a (j+1) i t - d.step b a j i t))
    4 (XY.freeState b).toMeasure ≤ a.val^3 * e

def paid (b : Length.Band) (a : Spacing) (j : ℕ) (D : ℝ) : Prop :=
  Grid.Net.reach (span a j) (d.trim j) ≤ innerRadius a 1 ∧
    ∀ i t, lpNorm (project b (domain a) (d.step b a j i t)) 4
      (XY.freeState b).toMeasure ≤ a.val^3 * D

def Gains (S : LatticeFamily) (K : Set (FieldLaw 2)) : Prop :=
  ∃ u : ℕ → ℝ, Summable u ∧ (∀ j, 0 ≤ u j) ∧
    ∀ᶠ j in atTop, ∀ Q ∈ K, ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing),
      Realization S b a z Q → ∀ᶠ k in atTop, d.gap (b k) (a k) j (u j)

theorem paid_of_gains (h : d.Gains S K) :
    ∃ D > (0:ℝ), ∀ Q ∈ K, ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing),
      Realization S b a z Q → ∀ᶠ j in atTop, ∀ᶠ k in atTop, d.paid (b k) (a k) j D := by
  obtain ⟨u,hu,hn,hh⟩ := h
  obtain ⟨m,hm⟩ := eventually_atTop.mp hh
  refine ⟨d.stepPrice m + ∑' j, u j,add_pos_of_pos_of_nonneg (d.stepPrice_pos _)
    (tsum_nonneg hn),fun Q hQ b a z h => ?_⟩
  filter_upwards [d.step_inside h.fine one_pos,eventually_ge_atTop m] with j hj hmj
  have ht : ∀ᶠ k in atTop, ∀ n ∈ Finset.Ico m j, d.gap (b k) (a k) n (u n) :=
    (eventually_all_finset _).mpr fun n hnj => hm n (Finset.mem_Ico.mp hnj).1 Q hQ b a z h
  filter_upwards [hj,ht,d.step_bound h.fine m] with k hk hg hq
  refine ⟨hk,fun i t => ?_⟩
  let W := fun n => d.step (b k) (a k) n i t
  have hw (n) : Continuous (W n) := (d.step_test _ _ _ _ _).continuous
  rw [mul_add]
  exact (telescope (b k) (domain (a k)) W hw hmj hu hn (pow_nonneg (a k).property.le 3)
    (fun n hnj => hg n hnj i t)).trans (add_le_add (hq _ _ _) le_rfl)

def column (b : Length.Band) (a : Spacing) (j : ℕ) : Table :=
  fun i t σ => (a.val^3)⁻¹ * d.step b a j i t σ

theorem column_test {b : Length.Band} {a : Spacing} {j : ℕ} {D : ℝ}
    (h : d.paid b a j D) (i t : Fin 3) :
    Contact.ScalarTest (domain a) (d.column b a j i t) := by
  have hw := d.step_test b a j i t
  refine ⟨continuous_const.mul hw.continuous,fun O σ =>
    congrArg ((a.val^3)⁻¹ * ·) (hw.invariant O σ),?_⟩
  intro σ τ he
  exact congrArg ((a.val^3)⁻¹ * ·)
    (hw.support.mono (Finset.coe_subset.mpr (Cut.box_subset h.1)) he)

theorem column_trace (b : Length.Band) (a : Spacing) (j : ℕ) (σ : Ω) :
    ∑ i, d.column b a j i i σ = 0 := by
  simp only [column,step,root,← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (Grid.gaussian_traceless (XY.freeState b) d.hk d.height
    (span a j) (d.trim j) σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
