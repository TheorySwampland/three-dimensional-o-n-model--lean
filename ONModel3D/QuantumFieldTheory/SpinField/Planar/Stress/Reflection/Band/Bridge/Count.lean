module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Disk.Count

/-! The sign multiplicity cost of identifying the center with the fixed exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Band.Path Construction.WallGate
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal internal_mono)

open Classical

private theorem aligned_xor {V E : Type} (g : Network V E) (w : E → Bool)
    (σ τ : V → Bool) (hs : g.Aligned w σ) (ht : g.Aligned w τ) :
    g.Aligned w (fun x => σ x ^^ τ x) := by
  intro e he
  exact congrArg₂ Bool.xor (hs e he) (ht e he)

private theorem signs_aligned {V E : Type} [Fintype V] [DecidableEq V]
    (g : Network V E) (w : E → Bool) :
    signs (g.Aligned w) = g.multiplicity w := by
  unfold signs Network.multiplicity
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

variable {r : Region} {b : Bond (A r) → Bool}

def factor (r : Region) : ℝ := Fintype.card (Node (A r) → Bool)

theorem factor_pos (r : Region) : 0 < factor r := by
  unfold factor
  exact_mod_cast Fintype.card_pos (α := Node (A r) → Bool)

def mult (τ : BondState (D r)) : ℝ := (graph (full (D r))).multiplicity (flat τ)

theorem mult_nonneg (τ : BondState (D r)) : 0 ≤ mult τ :=
  Network.multiplicity_nonneg _ _

theorem mult_bound (τ : BondState (D r)) (hb : Central b) :
    mult (saved τ) * (inner (restrict τ)).multiplicity b ≤ mult (combine τ b) * factor r ∧
    mult (combine τ b) * factor r ≤ 2 ^ count r.s r.L (recState τ) *
      (mult (saved τ) * (inner (restrict τ)).multiplicity b) := by

  have hc := sign_count ((graph (full (D r))).Aligned (flat (saved τ)))
    ((inner (restrict τ)).Aligned b) project (cutset (restrict τ))
    (aligned_xor _ _) (aligned_xor _ _) (fun _ h => lift_exists τ hb h)
  have he : (fun σ => (graph (full (D r))).Aligned (flat (saved τ)) σ ∧
      (inner (restrict τ)).Aligned b (σ ∘ project)) =
      (graph (full (D r))).Aligned (flat (combine τ b)) :=
    funext fun _ => propext (aligned_iff hb).symm
  simp only [he, signs_aligned] at hc
  refine ⟨hc.1, hc.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (card_cutset (restrict τ)))
    (mul_nonneg (mult_nonneg _) (Network.multiplicity_nonneg _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge
end
