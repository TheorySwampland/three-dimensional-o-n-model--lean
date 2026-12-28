module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Far
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A signed outer endpoint at a distant site

A two-wall estimate bounds the distant insertion against a reading in
the central cube. One more finite comparison places that reading under
the free law of the prescribed scale.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Critical NonGaussian StatisticalMechanics MeasureTheory Filter
open Construction Construction.WallGate
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {r : ℕ} {x : Site} {X F : Observable} {C : ℝ}

theorem half_cube_bound (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 5 ≤ r → ∀ F : Observable,
      IsBoundedObservable F → DependsOn F (box (2*r) : Set Site) →
      (∫ σ, |F σ| ∂(freeCube (2*r)).toMeasure) ≤
        C * ∫ σ, |F σ| ∂(freeCube r).toMeasure := by
  obtain ⟨C, _, hc⟩ := Angle.uniformCross_ratio ht (show (0 : ℝ) ≤ 2 by norm_num)
  refine ⟨Real.exp (2*C), Real.exp_pos _, fun r hr F hF hf => ?_⟩
  have hh : WallGate.Family (box (4*(2*r))) (fun _ : Unit => box (4*r))
      (fun _ => box (2*r)) (fun _ => cubeWall (4*r)) := by
    refine ⟨fun _ => Cut.box_subset (by omega), fun _ _ h => (h (Subsingleton.elim _ _)).elim,
      fun _ => Cut.box_subset (by omega), fun _ => Finset.sdiff_subset,
      fun _ => Finset.disjoint_left.mpr ?_,
      fun _ => Finset.inter_subset_left.trans (cube_inside (by omega))⟩
    exact fun _ hx hy => (Finset.mem_sdiff.mp hy).2 (Cut.box_subset (by omega) hx)
  have he : Angle.UniformCross (box (4*r)) (box (2*r)) (cubeWall (4*r)) C := by
    apply hc r (by exact_mod_cast hr) 0
    · intro y hy
      simpa only [sub_zero, Nat.cast_mul, Nat.cast_ofNat] using mem_box_norm.mp hy
    intro y hy z hz
    have hy' := mem_box_norm.mp hy
    have hz' := lt_of_not_ge (mt mem_box_norm.mpr (Finset.mem_sdiff.mp hz).2)
    rw [Nat.cast_sub (by omega : 1 ≤ 4*r)] at hz'
    push_cast at hy' hz'
    have hr' : (5:ℝ) ≤ r := by exact_mod_cast hr
    linarith [norm_sub_norm_le z y]
  simpa only [Fintype.prod_unique, freeCube] using
    hh.bounded_estimate Threshold.betaChi_pos.le ⟨0, origin_mem _⟩
      (C := fun _ => Real.exp (2*C)) (F := fun _ => F) (fun _ => Real.exp_pos _)
      (fun _ => he.cost (hh.disjoint ())) (fun _ => hF) (fun _ => hf)

theorem apart_two (h : 16 * (r:ℝ) < ‖x‖) : Apart ![x,0] r := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [dist_zero_left, dist_zero_right]

theorem two_wall (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (ha : Apart ![x,0] r) (hw : WallBound ν ![x,0] r C)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box r : Set Site))
    (hF : IsBoundedObservable F) (hf : DependsOn F (box r : Set Site)) :
    |∫ σ, X (moveSpin x σ) * F σ ∂ν.toMeasure| ≤
      C * (prediction X r * prediction F r) := by
  have hb (i : Fin 2) : IsBoundedObservable (![X,F] i) := by fin_cases i; exact hX; exact hF
  have hs (i : Fin 2) : DependsOn (![X,F] i) (box r : Set Site) := by fin_cases i; exact hx; exact hf
  have hz (σ : SpinConfiguration 2) : moveSpin 0 σ = σ := by funext i; simp [moveSpin]
  simpa [boxWord, Fin.prod_univ_two, hz] using hw.estimate hν hr ha hb hs

theorem far_bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ x : Site, 16 * ((2*r : ℕ) : ℝ) < ‖x‖ →
      ∀ X : Observable, IsBoundedObservable X → DependsOn X (box (2*r) : Set Site) →
      ∀ F : Observable, IsBoundedObservable F → DependsOn F (box (2*r) : Set Site) →
      |∫ σ, X (moveSpin x σ) * F σ ∂ν.toMeasure| ≤
        C * prediction X (2*r) * ∫ σ, |F σ| ∂(freeCube r).toMeasure := by
  obtain ⟨A,hA,ha⟩ := cost_inner ht
  obtain ⟨D,hD,hd⟩ := wallComparison_of_cost hν ⟨A,hA,eventually_atTop.mpr ⟨2,ha⟩⟩ 2
  obtain ⟨B,hB,hb⟩ := half_cube_bound ht
  have hg : Tendsto (fun r : ℕ => 2*r) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_mul_of_pos_left _ (by decide)) tendsto_id
  refine ⟨D*B, by positivity, ?_⟩
  filter_upwards [hg.eventually hd, eventually_ge_atTop 5] with r hh hr x hx X hX hs F hF hf
  have ht' := apart_two hx
  refine (two_wall hν (by omega) ht' (hh _ ht') hX hs hF hf).trans ?_
  have hf' := (prediction_le_integral (by omega : 0 < 2*r) hF.1
    (hF.integrable _)).trans (hb r hr F hF hf)
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hf' (prediction_nonneg _ _)) hD.le).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
