module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Ready

/-! Apply a cut at any radial offset from the actual cell, preserving the observed full report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track

open Critical Reference Finset WordJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Layer.Band.Tree (combine power extract)
open Recovery.Letter (Word)
open Meet.Reading (project)
open Meet.Separation (transition)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Cross (Place Full Push)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (Gate Joint crop add triple stage outcome)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h N D : ℕ}
    {K : Channel (width m) A} {S : Finset Site} {a : Cell}
    (hc : Meet.Mixing.Interior K) (hs : K.support (a.rim h) ⊆ S)

variable (hS : S ⊆ box (2*D)) (P : Place D (a.cost h) N m) (hH : a.cost h ≤ N)
local notation "Ω" => Full A A m (a.cost h) N
local notation "R" => Meet.Terminal.rule hc

variable (F : Kernel (↥S → A) I) (G : Kernel ((↥S → A) × (↥(a.rim h) → A)) J)

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
local notation "Q" => Cross.actual R q.toMeasure hH
local notation "E" => Kernel.pair (near hS P F) (far hS P G)
local notation "W" => Kernel.law E Q
local notation "T" => triple (report hs) (F.along Prod.fst) G

open Magnetic.Word.Random (Paid)
open Magnetic.Word.Screen (Band Half)
variable {k : ℕ} {δ : ℝ}

def band (a : Cell) (h : ℕ) : Band := ⟨a.r,h⟩

theorem low (i : Fin (k+1)) : a.r ≤ (band a h).low i := Nat.le_add_right ..
theorem high (i : Fin (k+1)) : (band a h).high i ≤ a.cost h := Band.high_le (band a h) i

theorem ordered (i : Fin (k+1)) : (band a h).low i ≤ (band a h).high i :=
  Nat.add_le_add_left (Nat.le_add_right ..) _

theorem deleted (hz : P.z = width m • a.z) (hf : Sides m a h F G) (i : Fin (k+1))
    (hh : Paid R q hH ((band a h).low i) (high i) δ) :
    ∃ (Ψ : Type) (_ : Fintype Ψ), Nonempty (Half W (P.view ∘ Prod.fst)
      (fun x => code A a h x.1.1) (fun x => x.2.1) (fun x => x.2.2)
      P.z m (band a h) i δ Ψ) := by
  obtain ⟨hi,ho⟩ := visible hS P F G hz hf (low i) (high i)
  exact Random.ready (ordered i) (high i) hH P (code A a h) hi ho hh rfl rfl

include hS in
theorem measure (hq : Homogeneous q) (hz : P.z = width m • a.z)
    (hf : Sides m a h F G) (hh : Paid R q hH a.r (le_refl (a.cost h)) δ) :
    Shield.mix univ (outcome q T) Prod.fst Ring.swap δ := by
  obtain ⟨hi,ho⟩ := visible hS P F G hz hf le_rfl le_rfl
  exact Random.convert_mix (Nat.le_add_right ..) le_rfl hH
    (Cross.panel_push R q.toMeasure _ le_rfl hH) (Random.reduced_nonneg _ le_rfl hH)
    hh hi ho (code A a h) (origin hc hs hS P hH F G hq hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track
end
