module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Merge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Cell
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The unweighted spin part of the first corner is a difference of
the smoothed cell and a bounded local remainder. Its support after
translation is still within a fixed number of cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy

open MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (region index tile)
open Stress.Fixed (IsBoundedObservable)
open Recovery.Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory
open Real (exp)
open Finset Function
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Reflect.Trial (rungAt rungAt_eq)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L N n t k m R : ℕ} {P : Sensor A 0 L}
    {μ : Measure (Word A N × Ω)} [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {C H d κ δ X : ℝ} {v b : Site} {j : Fin 3}

def zero (ν : ProbabilityMeasure Ω) (L : ℕ) (v : Site) (σ : Ω) :=
  (Carrier.cell L - level ν L (gen L)) (StatisticalMechanics.shift (Block.center 0 L v) σ)

theorem zero_local (ν : ProbabilityMeasure Ω) (L : ℕ) (hv : v ∈ box m) :
    DependsOn (zero ν L v) (region 0 L (box (m+7)) : Set Site) := by
  intro σ τ he
  have hs := Reflect.Trial.shifted_spins (L := L) (b := 7) (σ := σ) (τ := τ) v
    (fun _ hw => he _ (Block.mem_region.mpr (Reflect.Trial.window_box hv le_rfl hw)))
  have hc : Centered L 7 (fun _ : Site → Unit => level ν L (gen L)) :=
    supported_centered (supported_level (gen_supported L))
  have hq := hc.spins (fun _ => ()) hs
  change level ν L (gen L) _ = level ν L (gen L) _ at hq
  rw [zero,zero,Pi.sub_apply,Pi.sub_apply,hq]
  refine congrArg (· - level ν L (gen L) (StatisticalMechanics.shift (Block.center 0 L v) τ)) ?_
  unfold Carrier.cell
  refine sum_congr rfl fun g _ => congrArg (sign g * ·) ?_
  have hh : cells (step g) (fun _ => 1) ⊆ box 6 := by
    intro x hx
    refine (box_mem_iff _ _).mpr fun j => ?_
    have ht := mem_cells.mp hx j
    simp only [step] at ht
    split_ifs at ht <;> omega
  exact local_log L hh hs

theorem zero_tame (hν : IsFreeBoundaryState betaChi ν) (B : ℕ → ℝ) :
    ∃ E : ℕ → ℝ, ∀ L : ℕ, 1 ≤ L →
      Tame ν.toMeasure B (fun σ => reading L σ - ∫ τ, reading L τ ∂ν.toMeasure) →
      ∀ v, Tame ν.toMeasure E (zero ν L v) := by
  obtain ⟨D,_,hd⟩ := tame_family hν
  refine ⟨fun k => D k + B k,fun L hl hb v => ?_⟩
  let f := Carrier.cell L - level ν L (gen L)
  have hf : Tame ν.toMeasure (fun k => D k + B k) f := by
    have he : f = fun σ => Carrier.cell L σ - reading L σ - flux (2*L+1) (gen L) σ +
        (reading L σ - ∫ τ, reading L τ ∂ν.toMeasure) := funext fun σ => by
      simp only [f,Pi.sub_apply,level]
      ring
    rw [he]
    exact (hd L hl).add hb
  have hs := shift_preserving hν (Block.center 0 L v)
  exact hf.comp hs

theorem zero_error (h : Reported ν p P κ δ) (v : Site) (q : Word A N × Ω) :
    |rungAt ν P 1 v q.1 q.2 - zero ν L v q.2| ≤ 64*|Real.log κ| := by
  unfold rungAt carry zero
  rw [Pi.sub_apply,rung,sub_sub_sub_cancel_right,Nat.cast_one]
  exact cut_cell h.positive h.floor h.one _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy
end
