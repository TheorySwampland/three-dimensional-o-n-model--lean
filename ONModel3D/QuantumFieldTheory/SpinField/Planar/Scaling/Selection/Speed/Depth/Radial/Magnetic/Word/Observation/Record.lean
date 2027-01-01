module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Marginal

/-! Combine the three actual marginal identities and strict positivity of the report with the scalar comparison on the original observations. -/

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

def record (L : Kernel ((↥S → A) × Y) I) (R : Kernel ((↥S → A) × Y) J)
    (h : ∀ y, 0 < outcome q D y) : Switch.Record Y I J where
  full := outcome q (triple D L R)
  base := outcome q D
  fresh := outcome q (add D L)
  past := outcome q (add D R)
  nonneg := outcome_nonneg _ _
  pos := h
  left := Toll.left q D L R
  right := Toll.right q D L R
  bottom := by
    intro y
    unfold outcome
    rw [sum_comm]
    simp only [add,← mul_sum,L.one,mul_one]

theorem positive [Nonempty A] (hp : ∀ y, 0 < entries q S y)
    (hd : ∀ z y, 0 < D.mass z y) (y : Y) : 0 < outcome q D y :=
  sum_pos (fun z _ => mul_pos (hp z) (hd z y)) univ_nonempty

set_option maxHeartbeats 750000 in
theorem compare (hu : Reads (entries q S) U s i) (hq : ∀ y, 0 < entries q S y)
    (hd : ∀ y, 0 < outcome q D y) (hp : ∀ y, 0 < outcome p D y)
    (ht : 1 ≤ H) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hm : Shield.mix univ (outcome p Q) Prod.fst Ring.swap δ)
    (hn : Shield.mix univ (outcome q Q) Prod.fst Ring.swap δ)
    (h : Switch.Bound (record L R hd) (scalar Q U s i x k) (scalar D U s i x k)
      (scalar E U s i x k) (scalar P U s i x k) d M δ)
    (he : tested U s i p x k E ≤ δ) (hb : tested U s i p x k D ≤ δ) :
    tested U s i p x k Q ≤ tested U s i p x k P + 24*(H*δ + H⁻¹*M) := by
  rw [tested_scalar hu hq] at he hb
  rw [tested_scalar hu hq,tested_scalar hu hq]
  exact Switch.estimate (record L R hp) (record L R hd) _ _ _ _ ht hM hδ hm hn h he hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation
end
