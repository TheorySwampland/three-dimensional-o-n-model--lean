module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Product

/-! Replace the preliminary center by the true lattice vacuum
mean. The cost of this replacement is estimated on the final wall
by the one-source inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Classical Topology
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg gibbsAverage)
open Stress.Fixed.Construction (cubeWall freeCube prediction_wall)
open Stress.Fixed.Construction.WallGate
open NonGaussian (betaChi)
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Stress.Fixed.Construction (Apart boxWord)
open NonGaussian.Threshold (free_at_chi)
open Wall (vacuum)

variable {r m R k : ℕ} {σ C K d M ε : ℝ} {F G H : Observable}

def mean (F : Observable) : ℝ := ∫ ω, F ω ∂vacuum

theorem mean_price (ht : Current.BoundedTwist) :
    ∃ C > (0:ℝ), ∀ r ≥ 2, ∀ F : Observable, IsBoundedObservable F →
      DependsOn F (box r : Set Site) → |mean F| ≤ C * prediction F r := by
  obtain ⟨C,hC,hc⟩ := cost_inner ht
  refine ⟨C,hC,fun r hr F hf hs => ?_⟩
  have hx : Apart (fun _ : Fin 1 => 0) r := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  have hw := (wall_bound free_at_chi hC (by omega) (hc _ hr) hx).estimate free_at_chi
    (by omega) hx (X := fun _ => F) (fun _ => hf) (fun _ => hs)
  have he (ω : SpinConfiguration 2) :
      QFTInfra.Lattice.MaximalCorrelation.translate 0 ω = ω := by
    funext x
    simp [QFTInfra.Lattice.MaximalCorrelation.translate]
  unfold mean
  simpa only [boxWord, Fin.prod_univ_one, he, pow_one] using hw

theorem constant_price (hr : 0 < r) (a : ℝ) : prediction (constant a) r ≤ |a| := by
  have ha := bounded_constant a
  refine (Stress.Fixed.Construction.prediction_le_integral hr ha.1 (ha.integrable _)).trans_eq ?_
  change (∫ _ : SpinConfiguration 2, |a| ∂(freeCube r).toMeasure) = _
  rw [integral_const,probReal_univ,one_smul]

theorem centered_price (ht : Current.BoundedTwist) (he : 0 < ε) :
    ∃ n ≥ 1, ∀ᶠ r : ℕ in atTop, ∀ F : Observable, IsBoundedObservable F →
      DependsOn F (box r : Set Site) →
        prediction (F - constant (mean F)) (n*r) ≤ ε * prediction F r := by
  obtain ⟨C,hC,hc⟩ := mean_price ht
  obtain ⟨n,hn,h⟩ := recenter_price ht (show 0 < ε/(1+C) by positivity)
  refine ⟨n,hn,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with r hi hr F hf hs
  obtain ⟨c,hl⟩ := hi F hf hs
  have hk : r ≤ n*r := Nat.le_mul_of_pos_left _ hn
  have hf' := hf.sub (bounded_constant c)
  have hs' : DependsOn (F-constant c) (box (n*r) : Set Site) :=
    fun _ _ he' => congrArg (· - c) (Stress.Fixed.dependsOn_box_mono hk hs he')
  have hd : |c-mean F| ≤ C * prediction (F-constant c) (n*r) := by
    have hy : mean (F-constant c) = mean F-c := by
      unfold mean
      simp only [Pi.sub_apply,constant,integral_sub (hf.integrable _) (integrable_const c),
        integral_const,probReal_univ,one_smul]
    rw [abs_sub_comm,← hy]
    exact hc _ (hr.trans hk) _ hf' hs'
  rw [show F - constant (mean F) = F-constant c + constant (c-mean F) by
    funext ω; simp only [Pi.sub_apply,Pi.add_apply,constant]; ring]
  refine (Stress.Fixed.prediction_add_le hf' (bounded_constant _) _).trans ?_
  refine (add_le_add hl (((constant_price (by omega) _).trans hd).trans
    (mul_le_mul_of_nonneg_left hl hC.le))).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify
