module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Factor.Cell
import Mathlib.Tactic.Linarith

/-! At fixed width the logarithm of each single-cell density is
bounded. No uniform estimate in the cell width is needed here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root.Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped InnerProductSpace
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {L R : ℕ} {P : Sensor A 0 L} {κ : ℝ}

theorem increment_test (hκ : 0 < κ) (hP : Floor P κ) (hκ' : κ ≤ 1)
    (T : Finset Site) (i : Site) :
    ∃ C, ∀ x, Test (increment P x T i) C := by
  refine ⟨T.card*Carrier.cost L κ + (T.erase i).card*Carrier.cost L κ,fun x =>
    ⟨(measurable_load P x T).sub (measurable_load P x (T.erase i)),fun σ => ?_⟩⟩
  exact (abs_sub _ _).trans (add_le_add (load_growth hκ hP hκ' x T σ) (load_growth hκ hP hκ' x _ σ))

theorem siteLog_test (hκ : 0 < κ) (hP : Floor P κ) (T : Finset Site) (i : Site) :
    ∃ C, ∀ x, Test (siteLog P x T i) C := by
  let V := tile 0 L i
  let D := region 0 L (T.erase i)
  have hr : IsBoundedObservable (fun σ => Real.log (rimWeight V D σ)) := by
    apply IsBoundedObservable.of_continuous
    simp only [rimWeight,Real.log_exp]
    exact continuous_const.mul (continuous_finsetSum _ fun _ _ =>
      ((continuous_apply _).subtypeVal).inner (continuous_apply _).subtypeVal)
  obtain ⟨C,hC⟩ := hr.2
  refine ⟨C + |Real.log κ|,fun x => ⟨hr.1.add (P.measurable i (x i)).log,fun σ => ?_⟩⟩
  refine (abs_add_le _ _).trans (add_le_add (hC σ) ?_)
  have hs := hP σ i (x i)
  have ht := (P.read σ i).le_one (x i)
  rw [abs_of_nonpos (Real.log_nonpos (hκ.le.trans hs) ht),abs_of_nonpos (Real.log_nonpos hκ.le (hs.trans ht))]
  exact neg_le_neg (Real.log_le_log hκ hs)

/-- Both bounds are common to all reports at the given step. -/
theorem density_bounds (hκ : 0 < κ) (hP : Floor P κ) (hκ' : κ ≤ 1)
    (T : Finset Site) (i : Site) :
    ∃ a > (0:ℝ), ∃ b, ∀ x, Test (density P x T i) b ∧ ∀ σ, a ≤ density P x T i σ := by
  obtain ⟨C,hC⟩ := siteLog_test hκ hP T i
  obtain ⟨D,hD⟩ := increment_test hκ hP hκ' T i
  have hb (x σ) := abs_le.mp ((abs_sub _ _).trans (add_le_add ((hC x).2 σ) ((hD x).2 σ)))
  refine ⟨Real.exp (-(C+D)),Real.exp_pos _,Real.exp (C+D),fun x =>
    ⟨⟨((hC x).1.sub (hD x).1).exp,fun σ => ?_⟩,fun σ => Real.exp_le_exp.mpr (hb x σ).1⟩⟩
  rw [abs_of_pos (density_pos ..)]
  exact Real.exp_le_exp.mpr (hb x σ).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
