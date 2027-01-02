module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Prior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Forecast
import Mathlib.Tactic.Linarith

/-! The reports, alarms and fine magnetic readings for all earlier positions are in the recorded exterior of the next inspection. -/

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

open MeasureTheory StatisticalMechanics
open Shield.Lattice (Menu decay coefficient ranks span)
open Shield.Raw.Gate (low_cost)
open Chain.Scale.Report.Gain.Joining.Projection (costAt)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {N : ℕ} {η χ c₀ θ : ℝ}

open Shield.Lattice (Scene Query axis MeshScale probeAt gain theta)
open Shield.Lattice.Scene (maskAt)
open Shield.Layer (Sensor Issue)
open Shield.Layer.Issue (source)
open Shield.Raw (Weight Draw hits Evidence)
open Shield.Raw.Gate (Bundle)
open Shield.Frontier (reading moment)
open Shield.Cascade.Placement (rate shell)
open History (Stage Disclosure)
open Recovery.Letter (Word)
open Real (exp)
open Chain.Scale.Report.Gain

variable [Fintype I] {ℓ : ℕ} {σ : Sensor L}
    {B U : Type} [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    {s : List (Stage (Word B m × U))} {b₀ : U → B}
    {g : Menu ν m s.length η χ c₀} {i j : Position d} {c : Chart m n H t p d}
    {μ ϱ : Weight L.region (L.State B U)}

namespace Chart

variable [Nonempty B] [Nonempty U]

namespace Trails

variable (a : c.Trails s b₀ g ℓ k i₀ σ μ ϱ)

open Shield.Raw.Gate (Route ringLetters Recorded forecast predicted Floor)
open Shield.Cascade.Placement (Priced)

theorem remembers (h : Scheme g H t θ) (hp : Wide p) (hne : i ≠ j)
    (ho : j.2.val ≤ i.2.val) :
    Recorded (kept m n k i₀ ℓ p d t σ b₀ i).read (a.bundle j).score := by
  let u := ruler m n k i₀
  have hs : ((g.R:ℝ)+2)*u.side (rawLevel k i₀ (c.depth j)) ≤ reach p d t j / 2 := by
    have hd := c.span_le h.sensor k i₀ j
    change 100*((g.R:ℝ)+2)*u.side _ ≤ _ at hd
    linarith only [hd,reach_pos (t := t) p (by linarith only [h.large]) j]
  refine (a.ring j).alerts_saved g.step (a.plan j) u b₀ μ ϱ ?_
  intro x hx y hy
  have hh := from_visit (r := maskAt L s.length) h (a.ring j) hx
  exact previous hp h.large hne ho (hh.near (by linarith only [h.large]) (hy.trans hs))

def report (c : Chart m n H t p d) (L : Layout m) (b₀ : U → B) (k i₀ : ℕ)
    (i : Position d) :=
  ringLetters L b₀ (k+1+c.level i₀ i) (shell (c.u i) (c.z i))

def short (c : Chart m n H t p d) (L : Layout m) (b₀ : U → B) (k i₀ : ℕ)
    (i : Position d) :=
  Evidence.record (report c L b₀ k i₀ i)

def prior (c : Chart m n H t p d) (ℓ : ℕ) (σ : Sensor L) (b₀ : U → B) (k i₀ : ℕ)
    (i : Position d) :=
  (kept m n k i₀ ℓ p d t σ b₀ i).prior (short c L b₀ k i₀ i)

theorem order (h : Scheme g H t θ) (hp : Wide p) (hne : i ≠ j) (ho : j.2.val ≤ i.2.val)
    {T : Finset Site} {X : (Site → B) → ℝ}
    (hT : (T : Set Site) ⊆ Division.center n ⁻¹' annuli p t d j)
    (hx : DependsOn X (T : Set Site)) :
    let F := prior c ℓ σ b₀ k i₀ i
    Recorded (Λ := L.region) F (fun y => X (b₀ ∘ L.atom (k+1+i₀) y.2)) ∧
    Recorded F (a.bundle j).score ∧
    (short c L b₀ k i₀ j).Adds F := by
  let D := short c L b₀ k i₀ i
  have hd := D.right (kept m n k i₀ ℓ p d t σ b₀ i).read
  exact ⟨(kept_fine h hp hne ho (a.ring j) hT hx).mono hd,
    (a.remembers h hp hne ho).mono hd,
    (kept_letters h hp hne ho (a.ring j)).trans hd⟩

end Trails

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
