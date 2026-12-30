module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Label

/-! After the Gaussian reports are restored, the true and magnetic
parts of the history are exactly the records of the other centers
at this visit, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open Finset StatisticalMechanics Scale

variable {ν μ : State} {R : ℕ} {N X : ℝ} {U V J P : Finset Site}
    {Y₀ Y : Panel} {t : Grid β ν R N}

theorem Visit.history (q : t.Visit U) (J : Finset Site) (Y₀ Y : Panel) :
    Trial.Magnetic.old (truth J ∪ Y₀.read ∪ Y.read) ∪ t.other q.ω q.i q.S q.z q.b =
      Trial.Magnetic.labels (White.labels (J ∪ q.L) (Bridge.tags Y₀ ∪ Bridge.tags Y)) q.A := by
  rw [q.decompose]
  simp only [Trial.Magnetic.labels,White.labels,truth_union,image_union,Bridge.tags_read,Trial.Magnetic.old_union]
  ac_rfl

def Visit.Restored (q : t.Visit U) (μ : State) (X : ℝ) (V J P : Finset Site)
    (Y₀ Y : Panel) (e : ℝ) : Prop :=
  Trial.Substitute.Comparison (Trial.Magnetic.localH μ X V) (Trial.Magnetic.old (truth P))
    (Trial.Magnetic.labels (White.labels (J ∪ q.L) (Bridge.tags Y₀ ∪ Bridge.tags Y)) q.A)
    (Trial.Magnetic.old (truth q.F)) (Trial.Magnetic.fresh {q.trial}) (Trial.Magnetic.old (truth q.Z)) (t.continuation q.i) e

theorem local_of_visit (t : Grid β ν R N) {e : ℕ → ℝ}
    (hs : step t.J ≤ margin t.α / 16384) (hr : 1024*N^t.σ ≤ t.r)
    (h : ∀ q : t.Visit U, q.Restored μ X V J P Y₀ Y (e q.i))
    (ω : t.Ω U) (i : ℕ) (hi : i < t.f) :
    t.Local ω i (t.good ω i) (Trial.Magnetic.localH μ X V) (Trial.Magnetic.old (truth P))
      (Trial.Magnetic.old (truth J ∪ Y₀.read ∪ Y.read)) (e i) := by
  intro S hS b hb hu z hz ha
  let q : t.Visit U := ⟨ω,i,S,z,b,hi,hS,hb,hu,hz,ha,hs,hr⟩
  have hc := h q
  rw [Visit.Restored,← q.history] at hc
  exact hc

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan

section

variable {β : ℝ}

open Finset StatisticalMechanics Scale UniqueCFT.Entropy

namespace Grid
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N)

def Inductive (U W : Finset Site) (μ : State) (X : ℝ) (V P : Finset Site)
    (D : Finset Label) (B : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ e : ℕ → ℝ,
    (∀ i < t.f, 0 ≤ e i) ∧
    (∀ ω : t.Ω U, ∀ i < t.f, t.Local ω i (t.good ω i)
      (Trial.Magnetic.localH μ X V) (Trial.Magnetic.old (truth P)) (Trial.Magnetic.old (D ∪ (t.panel W s).read)) (e i)) ∧
    ∀ i < t.f, e i ≤ B / N^4 + B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height i) *
      (1 + cmi (Shell.H μ X V) (truth P) D (truth W))

end Grid

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan
end
