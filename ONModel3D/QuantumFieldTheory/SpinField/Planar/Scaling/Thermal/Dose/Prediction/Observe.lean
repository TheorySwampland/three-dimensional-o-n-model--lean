module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Centering an actual residual group on a shell. The lattice gap
includes one additional step so the support contains both endpoints
of every thermal bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction

open Critical Cumulant Forest Finset MeasureTheory QFTInfra.Foundation
open Stress.Fixed StatisticalMechanics.PhaseDiagram
open StatisticalMechanics (target)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition (wick Series power)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M R K k n m : ℕ} {B η : ℝ} {A : Finset (Label n)} {z : Label n}
  {x : Label n → LatticeBond} {r : Label n → ℝ}

def observe (y : Site) (F : Observable) : Observable := fun σ => F (QFTInfra.Lattice.MaximalCorrelation.translate (-y) σ)

theorem observe_shift (y : Site) (F : Observable) (σ : SpinConfiguration 2) :
    observe y F (QFTInfra.Lattice.MaximalCorrelation.translate y σ) = F σ := by
  apply congrArg F
  funext i
  simp [QFTInfra.Lattice.MaximalCorrelation.translate, ← add_assoc]

theorem observe_bounded (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K : ℕ) (x : Label n → LatticeBond) (flag : Bool) (j : Fin 2)
    (A : Finset (Label n)) (z : Label n) :
    IsBoundedObservable (observe (x z).1 (group ν T M R K x flag j A)) :=
  (IsBoundedObservable.of_continuous (continuous_group ..)).translate _

private theorem endpoints {p q : LatticeBond} (h : gap p q ≤ (m : ℝ)) :
    -q.1 + p.1 ∈ box m ∧ -q.1 + target p ∈ box m := by
  have hm : 1 ≤ m := Nat.one_le_cast.mp ((gap_one ..).trans h)
  have hs : -q.1 + p.1 ∈ box (m-1) := by
    rw [mem_box_norm,← sub_eq_neg_add,Nat.cast_sub hm,Nat.cast_one]
    unfold gap at h
    linarith
  have ht := (Pressure.step_mem_box_succ hs p.2).1
  rw [Nat.sub_add_cancel hm,add_assoc] at ht
  exact ⟨by
    rw [mem_box_norm,← sub_eq_neg_add]
    unfold gap at h
    linarith,ht⟩

theorem observe_depends (flag : Bool) (j : Fin 2) (h : ∀ i ∈ A, gap (x i) (x z) ≤ m) :
    DependsOn (observe (x z).1 (group ν T M R K x flag j A)) (box m : Set Site) := by
  intro σ τ he
  have ht (i) (hi : i ∈ A) :
      thermal ν T M R (x i) (QFTInfra.Lattice.MaximalCorrelation.translate (-(x z).1) σ) =
      thermal ν T M R (x i) (QFTInfra.Lattice.MaximalCorrelation.translate (-(x z).1) τ) := by
    obtain ⟨hu,hv⟩ := endpoints (h i hi)
    simp only [thermal,bondValue_apply,QFTInfra.Lattice.MaximalCorrelation.translate,he _ hu,he _ hv]
  have hl (i) (hi : i ∈ A) :
      leg ν R flag j (x i) (QFTInfra.Lattice.MaximalCorrelation.translate (-(x z).1) σ) =
      leg ν R flag j (x i) (QFTInfra.Lattice.MaximalCorrelation.translate (-(x z).1) τ) := by
    simp only [leg,QFTInfra.Lattice.MaximalCorrelation.translate,he _ (endpoints (h i hi)).1]
  unfold observe group
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun i hi => by rw [hl _ hi])
  unfold corrected wick
  exact Series.mul_congr (fun _ hs => prod_congr rfl fun i hi =>
    ht _ (mem_filter.mp (hs hi)).1) fun _ _ => rfl

theorem observe_shell (flag : Bool) (j : Fin 2) (hz : z ∈ A)
    (hk : 0 < k) (hb : 64 * (k : ℝ) ≤ B) :
    DependsOn (observe (x z).1 (group ν T M R K x flag j A))
      (box (max 1 (radius B η x r A)) : Set Site) := by
  refine observe_depends flag j fun i hi => ?_
  by_cases h : k ≤ radius B η x r A
  · have h' := le_mul_of_one_le_left (gap_pos (x i) (x z)).le
      (show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k from hk))
    exact h'.trans ((shell_large hk hb h hi hz).trans (Nat.cast_le.mpr (le_max_right ..)))
  have he : i = z := mem_singleton.mp (shell_single hk hb (lt_of_not_ge h) hz ▸ hi)
  rw [he]
  simp [gap]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction
end
