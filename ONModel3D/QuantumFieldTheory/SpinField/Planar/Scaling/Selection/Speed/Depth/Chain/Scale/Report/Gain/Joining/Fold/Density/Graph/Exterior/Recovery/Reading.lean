module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Criterion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Inject
import Mathlib.Tactic.Positivity

/-! Represent the projected observations by a bounded multilinear series. Removing the discount from the forcing preserves its polynomial orders and every weaker time bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

open Selection.Path.Series (Family)
open Filter Meet Network Resolve
open Arm (Sampling)
open Meet.Weight (Coeff)
open scoped Classical Topology

variable {X D E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w γ : ℕ → ℝ} {n : ℕ} {m j : ℤ}
    {f g : ℕ → Observation X D E}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 1536

section

variable (p : ∀ n, Probe X D n) (u : ℕ → Signal X D E)

def assembled (η : ℝ) : Family ℕ X (Both (D →L[ℝ] E)) :=
  fun s n => (p n).interpolate η (u n s)

theorem assembled_matched (η : ℝ) (s n : ℕ) (x : Fin n → X) :
    matched (assembled p u η s n x) := (p n).interpolate_matched _ _ _

variable {p u}

theorem assembled_bounded (p : ∀ n, Probe X D n)
    (hγ : ∀ i, 0 < γ i) (h : ∀ n, Order l w γ 0 (u n)) (i : ℕ) :
    BoundedCoeff l (assembled p u (γ i)) := by
  intro n
  obtain ⟨C,_,hc⟩ := h n i
  refine Asymptotics.IsBigO.of_bound
    ((∑ a, ∑ b, ‖(p n).entry (E := Both E) a b‖) * C) ?_
  filter_upwards [hc] with s hs
  rw [zpow_zero,mul_one] at hs
  rw [norm_one,mul_one]
  exact (p n).interpolate_bound (hγ i) hs

theorem assembled_read (p : ∀ n, Probe X D n)
    (hγ : ∀ i, 0 < γ i) (h : ∀ n, Order l w γ 0 (u n)) (i n : ℕ) :
    ∀ᶠ s in l, ∀ x y t,
      branch t (assembled p u (γ i) s n (fun _ => x)) y =
        weight (γ i) t • chosen p u n s x y t := by
  obtain ⟨C,_,hc⟩ := h n i
  filter_upwards [hc] with s hs
  exact (p n).interpolate_read (hγ i) hs

theorem assembled_close (hw : PositiveScale l w) (hγ : ∀ i, 0 < γ i)
    (h : ∀ n, Order l w γ 0 (u n) ∧ Negligible l w γ (chosen p u n-u n)) (i n M : ℕ) :
    ∀ᶠ s in l, ∀ x : X, ‖x‖ ≤ 1 → ∀ y : D, ‖y‖ ≤ 1 → ∀ t,
      ‖branch t (assembled p u (γ i) s n (fun _ => x)) y -
        weight (γ i) t • u n s x y t‖ ≤ w s^M := by
  filter_upwards [assembled_read p hγ (fun n => (h n).1) i n,
    (h n).2.test hw i M] with s hs he x hx y hy t
  rw [hs,← smul_sub,norm_smul,Real.norm_of_nonneg (weight_pos (hγ i) t).le]
  exact he x hx y hy t

end

section

variable {η : ℝ} {Y : Family ℕ X (Both (D →L[ℝ] E))}

def reading (η : ℝ) (Y : Family ℕ X (Both (D →L[ℝ] E))) (n : ℕ) :
    Signal X D E :=
  fun s x y t => unweight η t (Y s n (fun _ => x)) y

theorem reading_poly (η : ℝ) (Y : Family ℕ X (Both (D →L[ℝ] E))) (n s : ℕ) :
    Polynomial n (reading η Y n s) := by
  intro t
  exact ⟨((weight η t)⁻¹ • branch t).compContinuousMultilinearMap (Y s n),fun _ _ => rfl⟩

theorem reading_bounded (hη : 0 < η) (hγ : ∀ i, γ i ∈ Set.Ioc (0:ℝ) η)
    (hY : BoundedCoeff l Y) (w : ℕ → ℝ) (n : ℕ) :
    Order l w γ 0 (reading η Y n) := by
  obtain ⟨a,ha,h⟩ := uniform_coeff hY
  intro i
  refine ⟨a n,(ha n).le,?_⟩
  filter_upwards [h n] with s hs x hx y hy
  rw [zpow_zero,mul_one]
  have hb := (hs x).trans (mul_le_of_le_one_right (ha n).le (pow_le_one₀ (norm_nonneg x) hx))
  have he := (mul_le_of_le_one_right (norm_nonneg (Y s n (fun _ => x))) hy).trans hb
  intro t
  exact (relax (hγ i).1 (hγ i).2 (rated_unweight hη (Y s n (fun _ => x)) y) t).trans he

theorem reading_chosen (p : ∀ n, Probe X D n) (hγ : ∀ i, 0 < γ i)
    {u : ℕ → Signal X D E} (h : ∀ n, Order l w γ 0 (u n)) (i n : ℕ) :
    ∀ᶠ s in l, reading (γ i) (assembled p u (γ i)) n s = chosen p u n s := by
  filter_upwards [assembled_read p hγ h i n] with s hs
  funext x y t
  rw [reading,unweight,hs,inv_smul_smul₀ (weight_pos (hγ i) t).ne']

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
