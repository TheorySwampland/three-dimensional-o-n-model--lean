module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Replay

/-! The two endpoints, the marked site and the enlarged region in which a
small cube can hold a large fraction of the clock. The word reading retains
the terminal radii until after the test on the complete bridge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen

open MeasureTheory Filter NonGaussian Threshold Bridge Bridge.Chain
open Long.Cone Long.Cone.Calm
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open scoped ENNReal Classical

abbrev Law := ProbabilityMeasure (SpinConfiguration 2)

abbrev graph (N : ℕ) := freeGraph betaChi_pos.le (box N)

def weight {N : ℕ} (D : Finset Site) (x : ↥(box N)) : ℝ≥0∞ :=
  if x.val ∈ D then 1 else 0

abbrev ends {N : ℕ} (j : ℕ) : ↥(box N) → ℝ≥0∞ := weight (box (2^j))

abbrev mark {N : ℕ} (V : Annulus) (j : ℕ) : ↥(box N) → ℝ≥0∞ :=
  weight (Contact.region V j)

def depth (V : Annulus) := Nat.clog 2 (V.C+2)

def tile (V : Annulus) (j N : ℕ) : ↥(box N) → ℝ≥0∞ :=
  weight (box (4 * 2^(j+depth V)))

def volume {N : ℕ} (j : ℕ) (D : Set ↥(box N)) : ℝ≥0∞ :=
  (D.ncard : ℝ≥0∞) / ENNReal.ofReal (((2:ℝ)^j)^3)

def average (ν : Law) (V : Annulus) (j N : ℕ) (B : (↥(box N) → ℝ) → Set ↥(box N)) : ℝ≥0∞ :=
  ENNReal.ofReal (Contact.unit ν j) * mass (graph N) (ends j) [tile V j N]
    (fun u r => volume j (B r) * leg (graph N) (ends j) u r) 1

def Overflow (ν : Law) (V : Annulus) (j k : ℕ) (τ : ℝ) {N : ℕ}
    (r : ↥(box N) → ℝ) : Prop :=
  ∃ z ∈ box ((V.C+3)*2^j), τ * Contact.clock ν j <
    Marked.stay (Prediction.observedSites (box N) (Prediction.region z (2^(j-k)))) r

def highWord (ν : Law) (V : Annulus) (N j k : ℕ) (τ : ℝ) (e : Site × Site) (x : Site)
    (w : List ↥(box N)) : ℝ≥0∞ :=
  if h : e.1 ∈ box N ∧ e.2 ∈ box N ∧ x ∈ box N then
    Marked.read (graph N) 1 ⟨e.1,h.1⟩ ⟨e.2,h.2.1⟩
      (fun r => if Overflow ν V j k τ r then ENNReal.ofReal (1-r ⟨x,h.2.2⟩) else 0) w
  else 0

def highMass (ν : Law) (V : Annulus) (N j k : ℕ) (τ : ℝ) : ℝ≥0∞ :=
  ∑ x ∈ Contact.region V j, ∑ e ∈ Scaling.Thermal.Length.ends (V.a/2) (V.A+V.a/2) j x,
    ∑' w, ENNReal.ofReal (Contact.unit ν j) * highWord ν V N j k τ e x w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen
