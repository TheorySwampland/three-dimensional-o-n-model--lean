module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Value
import Mathlib.Tactic.FieldSimp

/-! Recover the physical slot of the density table before summing over time. Both selector symbols use the same table and the same continuous shell integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open Time (Margin extent)
open Flow.Room (Ample)
open QFTInfra.Foundation (Point)
open Real (exp log)
open scoped Topology Classical

set_option maxHeartbeats 2400000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 2048

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {δ θ : ℝ} {α u : Wide}

variable (a : Ample F N F.bound) (hf : Flow.Fit F)
    (h : Margin F δ) (s : F.Solvable ι N r o V)
local notation "D₁" => Time.density s h.unit h.arm
local notation "τ₀" => Time.discount F δ

open Chart.Phase (along geometric)

def layer (α : Wide) (T : F.Tables) (n : ℤ) :=
  phaseEntry Hulled r (Time.discount F δ) n (Term.layer h s α T)

omit [Nonempty κ] in
theorem layer_tax (α : Wide) (T : F.Tables) (n : ℤ) (i : Fin r)
    (c : Option (Fin F.ends.count)) (j : ℕ) (y : Point 2) :
    let p := hull F N c j y
    tax F N α δ c j y * layer h s α T n (Pi.single i 1) p =
      keep F N c j y * Touch.Halo.slot (D₁) T α n (p.1,p.2,i) := by
  intro p
  rw [layer,phaseEntry_single,Term.layer,Term.slot_apply,Term.compensate]
  change keep F N c j y * exp (δ * extent F p) * F.diagram.level α (Flow.pad p.1 p.2) *
    ((Time.discount F δ)^n.natAbs * (exp (-(δ * extent F p)) *
      ((Time.discount F δ)^(F.octave p.2.2.val).natAbs)⁻¹ *
      (D₁).map T (α,n,p.1,p.2,i))) = keep F N c j y *
    ((Time.discount F δ)^n.natAbs * ((Time.discount F δ)^(F.octave p.2.2.val).natAbs)⁻¹ *
      (D₁).map T (α,n,p.1,p.2,i) * F.diagram.level α (Flow.pad p.1 p.2))
  rw [Real.exp_neg]
  field_simp [(Real.exp_pos _).ne']

omit [Nonempty κ] in
theorem layer_trace (α : Wide) (T : F.Tables) (n : ℤ) (i : Fin r)
    (c : Option (Fin F.ends.count)) :
    trace T α n (D₁) N c i =
      total a hf h α c (layer h s α T n (Pi.single i 1)) := by
  rw [← total_count,trace]
  refine integral_congr_ae (.of_forall fun j => ?_)
  dsimp only
  rw [integral_apply]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [layer_tax h s α T n i c j y]

theorem tail_entry (α : Wide) (T : F.Tables) (n : ℤ) (d : Fin F.ends.count) (i : Fin r) :
    Flow.entry d i (Boundary.piece (τ₀) α n ((Exterior.tail h s).map T)) =
      total a hf h α (some d) (layer h s α T n (Pi.single i 1)) := by
  rw [← layer_trace,← tail_slot a hf h s,Boundary.entry_piece,Touch.Halo.slot,
    show (F.tail N s.density rfl).weight = Flow.Weight.one from rfl,
    Flow.Weight.one_level,mul_one,mul_one]

theorem bare_entry (α : Wide) (T : F.Tables) (n : ℤ) (d : Fin 1) (i : Fin r) :
    Flow.entry d i (Boundary.piece (τ₀) α n ((Exterior.bare h s).map T)) =
      total a hf h α none (layer h s α T n (Pi.single i 1)) := by
  rw [← layer_trace,← bare_slot a hf h s T α n d,Boundary.entry_piece,Touch.Halo.slot,
    show (bareSymbol s).weight = Flow.Weight.one from rfl,
    Flow.Weight.one_level,mul_one,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
