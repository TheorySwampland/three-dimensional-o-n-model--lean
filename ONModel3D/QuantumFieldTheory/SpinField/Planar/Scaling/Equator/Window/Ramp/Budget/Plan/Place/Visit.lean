module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Finite

/-! After the Gaussian reports are restored, the true and magnetic
parts of the history are exactly the records of the other centers at
this visit. This identifies the comparison used by the grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics Scale
open Trial.Magnetic (old fresh localH labels)
open Trial.Substitute (Comparison)
open Bridge (tags)

variable {ν μ : State} {R : ℕ} {N X : ℝ} {U V J P : Finset Site}
    {Y₀ Y : Panel} {t : Grid ν R N}

theorem Visit.history (q : t.Visit U) (J : Finset Site) (Y₀ Y : Panel) :
    old (truth J ∪ Y₀.read ∪ Y.read) ∪ t.other q.ω q.i q.S q.z q.b =
      labels (White.labels (J ∪ q.L) (tags Y₀ ∪ tags Y)) q.A := by
  rw [q.decompose]
  simp only [labels,White.labels,truth_union,image_union,Bridge.tags_read,Trial.Magnetic.old_union]
  ac_rfl

def Visit.Restored (q : t.Visit U) (μ : State) (X : ℝ) (V J P : Finset Site)
    (Y₀ Y : Panel) (e : ℝ) : Prop :=
  Comparison (localH μ X V) (old (truth P))
    (labels (White.labels (J ∪ q.L) (tags Y₀ ∪ tags Y)) q.A)
    (old (truth q.F)) (fresh {q.trial}) (old (truth q.Z)) (t.continuation q.i) e

theorem local_of_visit (t : Grid ν R N) {e : ℕ → ℝ}
    (hs : step t.J ≤ margin t.α / 16384) (hr : 1024*N^t.σ ≤ t.r)
    (h : ∀ q : t.Visit U, q.Restored μ X V J P Y₀ Y (e q.i))
    (ω : t.Ω U) (i : ℕ) (hi : i < t.f) :
    t.Local ω i (t.good ω i) (localH μ X V) (old (truth P))
      (old (truth J ∪ Y₀.read ∪ Y.read)) (e i) := by
  intro S hS b hb hu z hz ha
  let q : t.Visit U := ⟨ω,i,S,z,b,hi,hS,hb,hu,hz,ha,hs,hr⟩
  have hc := h q
  rw [Visit.Restored,← q.history] at hc
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
