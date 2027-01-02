module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two square-root discounts pay separately for the last step and for every shorter coefficient in the prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Line (fee)
open scoped Topology Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {r ρ σ : ℝ}
    {J : Steps X} {a : ℤ} {j n s : ℕ}

def Rate (l : Filter ℕ) (good : ℕ → Prop) (J : Steps X) (n : ℕ) (ρ σ : ℝ) : Prop :=
  ∃ C : ℕ → ℝ, (C =O[l] fun _ => (1:ℝ)) ∧ (∀ s, 0 ≤ C s) ∧
    ∀ s, good s → ∀ a j, fee ρ σ a j * ‖J a j s n‖ ≤ C s

def Slow (l : Filter ℕ) (good : ℕ → Prop) (J : Steps X) : Prop :=
  ∀ n {ρ σ : ℝ}, ρ ∈ Set.Ioo (0:ℝ) 1 → σ ∈ Set.Ioo (0:ℝ) 1 → Rate l good J n ρ σ

theorem fee_nonneg (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hσ : σ ∈ Set.Ioo (0:ℝ) 1) (a : ℤ) (j : ℕ) :
    0 ≤ fee ρ σ a j :=
  mul_nonneg (pow_nonneg hρ.1.le _) (pow_nonneg hσ.1.le _)

theorem renew {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hr : 0 ≤ r) (hσ : σ ∈ Set.Ioo (0:ℝ) 1) :
    σ * ((t + r/(1-σ)*u) + r*u) ≤ t + r/(1-σ)*u := by
  have h : 0 < 1-σ := sub_pos.mpr hσ.2
  have he : (1-σ) * (r/(1-σ)*u) = r*u := by
    rw [← mul_assoc,mul_div_cancel₀ _ h.ne']
  rw [mul_add]
  exact (add_le_add le_rfl (mul_le_of_le_one_left (mul_nonneg hr hu) hσ.2.le)).trans
    (by linarith only [he,mul_nonneg h.le ht])

theorem propagate (hr : 0 ≤ r) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1)
    (hσ : σ ∈ Set.Ioo (0:ℝ) 1) (hs : Safe r J s)
    {G : ℝ} (hG : 0 ≤ G)
    (ht : ∀ a j, fee ρ σ a j *
        (∑ i ∈ range n, ‖J a j s (i+1)‖ * ‖run r J a j s (n-(i+1))‖) ≤ G)
    (a : ℤ) (j : ℕ) :
    fee ρ σ a j * ‖run r J a j s n‖ ≤
      ‖constFormalMultilinearSeries ℝ X (1:ℝ) n‖ + r/(1-σ)*G := by
  induction j with
  | zero =>
    rw [fee,pow_zero,mul_one,run]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hρ.1.le hρ.2.le)).trans
      (le_add_of_nonneg_right (mul_nonneg (div_nonneg hr (sub_pos.mpr hσ.2).le) hG))
  | succ j ih =>
    refine (mul_le_mul_of_nonneg_left (next_bound hr hs a j n)
      (fee_nonneg hρ hσ _ _)).trans ?_
    have hfee : fee ρ σ a (j+1) = σ * fee ρ σ a j := by rw [fee,fee,pow_succ]; ring
    rw [hfee,mul_assoc,mul_add (fee ρ σ a j),mul_left_comm (fee ρ σ a j) r]
    exact (mul_le_mul_of_nonneg_left
      (add_le_add ih (mul_le_mul_of_nonneg_left (ht a j) hr)) hσ.1.le).trans
      (renew (norm_nonneg _) hG hr hσ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power
end
