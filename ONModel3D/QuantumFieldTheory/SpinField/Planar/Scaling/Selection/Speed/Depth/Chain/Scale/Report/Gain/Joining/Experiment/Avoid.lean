module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Symmetric
import Mathlib.Tactic.Linarith

/-! Choose a common small contraction of a finite word avoiding every half-grid incidence after any signed rotation and rational rescaling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter QFTInfra.Foundation
open Selection.Network
open Selection.Network.Eliminate (Label pointVector turned)
open Selection.Letter.Packet.Field.Annulus.Symmetry (moved_point)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Stress Stress.Insertion.Radial
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Uniqueness.Rank.Radial.Projection (Separates combine)
open scoped Classical RealInnerProductSpace Topology

namespace Price

variable {a b Δ : ℝ} {Q : FieldLaw 2}

def Untied (w : Word) : Prop :=
  ∀ (g : Group3) i (m n : ℕ), Clear (((m:ℝ) / n) • point_linear g.1 (w.point i))

abbrev FreeLabel (a b : ℝ) := {w : Label a b // Untied w.val}

theorem below_one (w : Word) {l : ℝ} (hl : l < 1) :
    ∃ t ∈ Set.Ioo l 1, ∀ (g : Group3) i (m n : ℕ),
      Clear (((m:ℝ) / n) • point_linear g.1 ((t • w.point) i)) := by
  let I := Group3 × Fin w.length × ℕ × ℕ × Fin 3 × ℤ
  let p (i : I) : ℝ := ((i.2.2.1:ℝ) / i.2.2.2.1) *
    point_linear i.1.1 (w.point i.2.1) i.2.2.2.2.1
  let bad (i : I) := ((i.2.2.2.2.2:ℝ)-1/2) / p i
  obtain ⟨t,hn,hl',hu⟩ := ((Set.countable_range bad).dense_compl ℝ).exists_between hl
  refine ⟨t,⟨hl',hu⟩,fun g i m n j k he => hn ⟨(g,i,m,n,j,k),?_⟩⟩
  simp only [Pi.smul_apply,map_smul,smul_eq_mul] at he
  have h₀ : (k:ℝ) - 1/2 ≠ 0 := by
    rcases le_or_gt k 0 with h|h
    · have hh : (k:ℝ) ≤ 0 := by exact_mod_cast h
      linarith
    have hh : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith
  have hh : (k:ℝ) - 1/2 = t * p (g,i,m,n,j,k) := by
    dsimp only [p]
    rw [mul_left_comm]
    linarith only [he]
  have hp : p (g,i,m,n,j,k) ≠ 0 := fun hz => h₀ (hh.trans (by rw [hz,mul_zero]))
  exact (div_eq_iff hp).mpr hh

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
