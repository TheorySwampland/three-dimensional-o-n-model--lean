module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Strict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Reconstruction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Deficit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Sign

/-! Remove the positive box multiplier after reconstructing all joint
distributions. A negative diagonal cumulant in the original unit is
enough to obtain strict negativity on arbitrary positive quartets. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open QFTInfra.WightmanAxiom
open Length (Band input first in_band)
open StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {P : FieldLaw 2} {a : ℕ → Spacing} {b : ℕ → Band}

namespace Reconstruction

private theorem constant (β : Band) (A : Spacing) :
    HasFieldLimit atTop (fun _ : ℕ => sample β A) (sample β A) := by
  have hi (n : ℕ) (f : Fin n → SpinTest 2) :
      Integrable (fun ω : Field 2 => ∏ i, ω (f i)) (sample β A).toMeasure :=
    (isLatticeField _).integrable _ _ (OrderedPhase.continuous_product f)
  exact ⟨tendsto_const_nhds, fun n f => ⟨hi n f,fun _ => hi n f,tendsto_const_nhds⟩⟩

theorem fourth_direction (hl : HasFieldLimit atTop (fun j => sample (b j) (a j)) P)
    {e : SpinSpace 2} (he : ‖e‖ = 1) (f : Fin 4 → RealTest) :
    fourthCumulant P e f = fourthCumulant P first f := by
  refine tendsto_nhds_unique_of_eventuallyEq (Ratio.tendsto_fourthCumulant hl e f)
    (Ratio.tendsto_fourthCumulant hl first f) (Eventually.of_forall fun j => ?_)
  exact Ratio.fourthCumulant_eq_component (input (b j)).symmetric
    (F := latticeField (weight (b j))) (z := weight (b j)) (a := fun _ => a j)
    (Eventually.of_forall fun _ => rfl) (constant (b j) (a j)) 0 he f

theorem fourth_nonpos (ha : Vanishing a)
    (hl : HasFieldLimit atTop (fun j => sample (b j) (a j)) P)
    (f : Fin 4 → RealTest) (hf : IsQuartet f) : fourthCumulant P first f ≤ 0 := by
  apply le_of_tendsto (Ratio.tendsto_fourthCumulant hl first f)
  filter_upwards [Tendsto.eventually_le_const zero_lt_one ha] with j hj
  have hi := input (b j)
  have hF := Mesh.normalized_of_lattice
    (isLatticeField (N := 2) (varianceUnit _ hi.positive.twoPoint_nonneg))
  have hd : ∀ i x, |f i x| ≤ f i x := fun i x => (abs_of_nonneg ((hf i).2 x)).le
  exact neg_nonneg.mp ((abs_nonneg _).trans (hi.grid_domination hF
    (Mesh.free_latticeCumulant_nonpos (in_band (b j).property).1.le) hj hd))

theorem strict (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => sample (b j) (a j)) P)
    (hneg : fourthCumulant P first (fun _ => plateau) < 0) :
    ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
      fourthCumulant P e f < 0 := by
  intro e he f hf
  rw [fourth_direction hl he]
  have hn := fourth_nonpos ha hl
  obtain ⟨M,hm,hj⟩ := exists_joint ha hl
  obtain ⟨W,hW⟩ := realize ha hl hm hj
  have hs := Length.Newton.Strict.exists_separated hm hj 0 hn
    ⟨plateau, plateau_ne_zero, plateau_nonneg, hneg⟩
  exact Length.Newton.Strict.negative_of_separated hW 0 hn hs f hf

end Reconstruction

variable {S : LatticeFamily} {z : ℕ → Spacing}

theorem Realization.reconstructs (h : Realization S b a z P) (hS : IsRawField S) :
    ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)), Reconstructs P M W := by
  obtain ⟨k,r,hk,hr,_,hl⟩ := h.boxRatio hS
  obtain ⟨M,hm,hj⟩ := Reconstruction.exists_joint (h.fine.subseq hk) hl
  obtain ⟨W,hW⟩ := Reconstruction.realize (h.fine.subseq hk) hl hm hj
  have hx := reconstructs_smul hW ⟨r⁻¹,inv_pos.mpr hr⟩
  have he : (P.map (fun ω => r • ω)).map (fun ω => r⁻¹ • ω) = P := by
    rw [map_smul_map_smul, inv_mul_cancel₀ hr.ne']
    simp only [one_smul]
    exact ProbabilityMeasure.toMeasure_injective Measure.map_id
  rw [he] at hx
  exact ⟨_,_,hx⟩

theorem Realization.strict_quartet (h : Realization S b a z P) (hS : IsRawField S)
    (hneg : fourthCumulant P first (fun _ => plateau) < 0) :
    ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
      fourthCumulant P e f < 0 := by
  obtain ⟨k,r,hk,hr,_,hl⟩ := h.boxRatio hS
  have hn := Reconstruction.strict (h.fine.subseq hk) hl (by
    rw [fourthCumulant_map_smul]
    exact mul_neg_of_pos_of_neg (pow_pos hr _) hneg)
  intro e he f hf
  have hs := hn e he f hf
  rw [fourthCumulant_map_smul] at hs
  exact neg_of_mul_neg_right hs (pow_nonneg hr.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
