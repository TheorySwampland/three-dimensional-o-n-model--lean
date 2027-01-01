module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Record

/-! All prices are computed before displacement. In particular no high coefficient is charged to the second true law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [MeasurableSpace A]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k : ℕ} {x : X}
    {p q : Letters A} {M ε : ℝ}
open Magnetic.Word.Toll (evaluate)
open Meet.Reading (project)
variable {α : ℝ} {d : ℕ} {f g : X → Direction}
variable {Y : Type} [Fintype Y] {D : Kernel (↥S → A) Y}
    {L : Kernel ((↥S → A) × Y) I} {R : Kernel ((↥S → A) × Y) J} {η H δ : ℝ}
local notation "Q" => triple D L R
local notation "E" => add D L
local notation "P" => add D R

def Charge (F : Kernel (↥S → A) I) (U : ℤ → Reference.Expansion ℕ A X)
    (s : ℕ) (i : ℤ) (x : X) (k d : ℕ) (M : ℝ) :=
  Survey.sparseCost F.mass U s i x k 2 ≤ M ∧
  Survey.sparseCost F.mass U s i x k 4 ≤ M ∧
  Survey.sparseCost F.mass U s i x k (d*2) ≤ M

theorem projected {Ω : Type} [Fintype Ω] {w : Ω → ℝ} {π : Ω → I}
    (h : Magnetic.Word.Cross.Push w (outcome q F) π)
    (hu : Reads (entries q S) U s i)
    (he : Charge F U s i x k d M) :
    Shield.size univ w k 2 (fun y => density F U s i x (π y)) ≤ M :=
  (h (fun a => testNorm k 1 (density F U s i x a)^2)).trans_le (Latent.size hu he.1)

set_option maxHeartbeats 800000 in
theorem charged (hu : Reads (entries q S) U s i) (ha : 0 < α) (hα : α ≤ 1/4)
    (hd : ∀ y, 0 < outcome q D y)
    (h₁ : Charge Q U s i x k d M) (h₂ : Charge D U s i x k d M)
    (h₃ : Charge E U s i x k d M) (h₄ : Charge P U s i x k d M)
    (hh : α^d*M ≤ δ)
    (ht : ∑ y, outcome q Q y *
      |scalar Q U s i (α • x) k y * scalar D U s i (α • x) k y.1 -
        scalar P U s i (α • x) k (y.1,y.2.2) * scalar E U s i (α • x) k (y.1,y.2.1)| ≤ δ) :
    Switch.Bound (record L R hd) (scalar Q U s i (α • x) k) (scalar D U s i (α • x) k)
      (scalar E U s i (α • x) k) (scalar P U s i (α • x) k) d M δ := by
  have he : α ≤ 1 := by linarith
  exact ⟨moment hu ha he h₁.1,moment hu ha he h₂.1,moment hu ha he h₃.1,
    moment hu ha he h₄.1,moment hu ha he h₃.2.1,moment hu ha he h₄.2.1,
    (rare hu ha hα h₂.2.2).trans hh,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation
end
