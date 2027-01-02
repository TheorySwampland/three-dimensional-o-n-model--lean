module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Live
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Reduce
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Freezing the measured table recovers the autonomous charged operator exactly. The two intermediate discounts cancel before the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Network Resolve
open Shell (jump)
open scoped Classical Topology

variable {X D E P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace P] {γ η ρ σ : ℝ} {k d : ℕ} {c : ℕ → ℝ}

local notation "Col" => D →L[ℝ] E
local notation "Hist" => Both (D →L[ℝ] E)
local notation "Info" => Table.Map (Line.Index P)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 8192

theorem weight_mul (ρ η : ℝ) (t : ℤ) :
    weight (ρ*η) t = weight ρ t * weight η t := by
  rw [weight,weight,weight,mul_pow]

theorem read_row (hρ : 0 < ρ) (hη : η ∈ Set.Ioc (0:ℝ) 1) (hσ : 0 < σ)
    (hγ : γ ∈ Set.Ioo (0:ℝ) (ρ*η)) (out : Bool) (k d : ℕ)
    (L : Table.Map P →L[ℝ] E →L[ℝ] E) (c : ℕ → ℝ)
    (a : Info) (u : Hist) (t : ℤ) (j : ℕ) (z : Table.Map P)
    (he : sample P t j a = Line.fee ρ σ t j • z) :
    branch t (reduce γ (ρ*η) (row D η σ out k d L c j a u)) =
      weight γ t • (c j • L z).comp
        ((weight η (t+jump k out d j))⁻¹ • branch (t+jump k out d j) u) := by
  have hr := weight_pos hρ t
  have ht := weight_pos hη.1 t
  have hj := pow_pos hσ j
  rw [reduce_read hγ,row,_root_.smul_apply,_root_.smul_apply,map_smul,
    localRow_at hη,he,map_smul,ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,weight_ratio,weight_mul,
    show Line.fee ρ σ t j = weight ρ t * σ^j from rfl]
  simp only [smul_smul]
  congr 1
  field_simp

theorem frozen_row (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    (hσ : σ ∈ Set.Ioo (0:ℝ) 1) (hγ : γ ∈ Set.Ioo (0:ℝ) (ρ*η))
    (out : Bool) (k d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E) (c : ℕ → ℝ)
    (a : Table.Map (P × ℕ)) (u : Hist) (j : ℕ) :
    reduce γ (ρ*η) (row D η σ out k d L c j (Line.lift P hρ hσ a) u) =
      roll D γ (jump k out d j) (Boundary.fee L c j a) (reduce γ η u) := by
  have hg : γ ∈ Set.Ioo (0:ℝ) η :=
    ⟨hγ.1,hγ.2.trans_le (mul_le_of_le_one_left hη.1.le hρ.2.le)⟩
  have hp : γ ∈ Set.Ioc (0:ℝ) 1 := ⟨hg.1,hg.2.le.trans hη.2⟩
  refine both_ext (reduce_matched hγ _) (roll_matched hp ..) fun t => ?_
  have he : sample P t j (Line.lift P hρ hσ a) =
      Line.fee ρ σ t j • Boundary.level P j a := by
    refine Table.ext fun p => ?_
    rw [sample_apply,Line.lift_apply]
    exact congrArg (Line.fee ρ σ t j * ·) (Boundary.level_apply j a p).symm
  rw [read_row hρ.1 hη hσ.1 hγ _ _ _ _ _ _ _ _ _ _ he,roll_read hp,
    reduce_read hg,weight_ratio,Boundary.fee,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_smul]
  simp only [smul_smul]
  have ht := weight_pos hγ.1 (t+jump k out d j)
  congr 1
  field_simp

theorem frozen [CompleteSpace E] (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    (hσ : σ ∈ Set.Ioo (0:ℝ) 1) (hγ : γ ∈ Set.Ioo (0:ℝ) (ρ*η))
    (hk : 1/2 < γ^k) (hs : 1/2 < σ*η^k)
    (out : Bool) (d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E)
    (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j) (a : Table.Map (P × ℕ)) (u : Hist) :
    reduce γ (ρ*η) (live D η σ out k d L c (Line.lift P hρ hσ a) u) =
      charged D γ out k d L c a (reduce γ η u) := by
  have hg : γ ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨hγ.1,hγ.2.le.trans ((mul_le_of_le_one_left hη.1.le hρ.2.le).trans hη.2)⟩
  have hb := live_sum hη hσ.1 hs out d L hc (Line.lift P hρ hσ a) u
  apply ((reduce γ (ρ*η)).hasSum hb).unique
  exact (charged_sum hg hk out d L hc a (reduce γ η u)).congr_fun fun j =>
    frozen_row hρ hη hσ hγ out k d L c a u j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
