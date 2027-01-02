module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost.Card
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Payment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The common chart creates only those extra entries whose physical scale is comparable to or larger than their own shell. Count them by the total reference volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Chain.Scale.Report.Gain.Joining.Shield.Lattice (axis)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Volume (diameter size_le)
open scoped Classical Topology

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n : ℕ} {H t : ℝ}

open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (MeshScale)
open Shield.Cascade.Placement (rate)
open Experiment (Layout)
open Real (log)

variable {k i₀ R : ℕ} {L : Layout m} {C : ℝ}

def Ceiling (m R : ℕ) (C : ℝ) :=
  ∀ {I : Type} [Fintype I] {p : I → Spot} {d : I → ℕ} {n : ℕ} {H t : ℝ},
    100 ≤ t → ∀ (c : Chart m n H t p d) (k i₀ : ℕ) (L : Layout m),
      (Chart.ruler m n k i₀).Allowance (L := L) (Chart.rawLevel k i₀ c.top) R
        (fun i : Position d => (p i.1).x) (reach p d t) C (rate p d t)

theorem ceiling (hm : 0 < m) (R : ℕ) : ∃ C > (0:ℝ), Ceiling m R C := by
  let U : ℝ := 4 + 2*R*(64*(width m:ℝ))
  have hU : 4 ≤ U := le_add_of_nonneg_right (by positivity)
  obtain ⟨C,hC,h⟩ := Cost.card_le hm U (by linarith only [hU])
  refine ⟨C,hC,?_⟩
  intro I _ p d n H t ht c k i₀ L B hB
  have ht' : 4 ≤ t := by linarith only [ht]
  let u := Chart.ruler m n k i₀
  refine h p d t ht' B u.side u.positive u.step ?_
  intro x hx
  obtain ⟨i,hx,hd,he⟩ := hB _ hx
  rw [c.at_raw_level] at hx
  refine ⟨hx.trans ?_,i.1,hd.trans (mul_le_mul_of_nonneg_right hU (u.positive _).le),
    (Chart.inner_scale ht' p i).trans ?_⟩
  · have hu := mul_le_mul_of_nonneg_left c.high
      (mul_nonneg zero_le_two (Nat.cast_nonneg (α := ℝ) R))
    have hv : 0 ≤ diameterAt p := Network.Volume.diameter_nonneg _ _
    unfold U
    linarith only [hu,hv]
  exact le_trans (by linarith only [he,reach_pos p ht' i] :
    reach p d t i ≤ u.side (L.level x))
    (le_mul_of_one_le_left (u.positive _).le (by linarith only [hU]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
