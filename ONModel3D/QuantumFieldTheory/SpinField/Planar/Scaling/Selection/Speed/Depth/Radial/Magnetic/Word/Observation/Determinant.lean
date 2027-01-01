module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Error

/-! The defect is read on exactly the same full and marginal kernels as the comparison of the two laws. -/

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

local notation "W" => stage D L R U s i (α • x)

set_option maxHeartbeats 1400000 in
theorem bound (hu : Reads (entries q S) U s i) (ha : 0 < α) (hα : α ≤ 1/4)
    (hd : ∀ y, 0 < outcome q D y) (hM : 0 ≤ M)
    (h₁ : Charge Q U s i x k d M) (h₂ : Charge D U s i x k d M)
    (h₃ : Charge E U s i x k d M) (h₄ : Charge P U s i x k d M)
    (hh : α^d*M ≤ δ)
    (ht : α^(k+1)*M + (k+1:ℝ)*η + α^(k+1)*M ≤ δ)
    (he : ∀ r ≤ k, ∑ y, outcome q Q y * |coeff r ((W y).defect 0)| ≤ η) :
    Switch.Bound (record L R hd) (scalar Q U s i (α • x) k) (scalar D U s i (α • x) k)
      (scalar E U s i (α • x) k) (scalar P U s i (α • x) k) d M δ := by
  refine charged hu ha hα hd h₁ h₂ h₃ h₄ hh (le_trans ?_ ht)
  exact determinant (u := fun y x => density Q U s i x y)
    (v := fun y x => density D U s i x y.1)
    (a := fun y x => density P U s i x (y.1,y.2.2))
    (b := fun y x => density E U s i x (y.1,y.2.1))
    (x := x) (k := k) (outcome_nonneg q Q) ha (by linarith) hM
    (fun y => graded Q U s i y) (fun y => graded D U s i y.1)
    (fun y => graded P U s i (y.1,y.2.2)) (fun y => graded E U s i (y.1,y.2.1))
    (Latent.size hu h₁.1) (projected (Toll.base q D L R) hu h₂)
    (projected (Toll.earlier q D L R) hu h₄) (projected (Toll.inside q D L R) hu h₃) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation
end
