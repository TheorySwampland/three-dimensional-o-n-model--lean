module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Faithful
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Link
import Mathlib.Tactic.Positivity

/-! Discharge the conditional and signed parts of one real relay
transition. The same law supplies the formal Gram inverse and both
comparisons of the private row and column packets. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Context

open Critical Reference Network TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open Meet.Graph (Entries)
open scoped Classical Matrix

attribute [local instance] Panel.finite

variable {A κ : Type} [Fintype A] [Nonempty A] [Fintype κ] [DecidableEq κ]
    {m N j B n i L D : ℕ} {R ρ r : Spacing} {ε : ℝ}
    {K : Channel (width m) A} {F : Flow.Frame κ} {p : Site}
    {Q : Model (↥(domain m j) → A)} {M G : Matrix κ κ ℝ}
    (d : Fee κ) (h : Context K N j B n p R ρ F d.book ε r) (hi : i < n)
    (f : ℕ → Readout A Direction m N j ρ) (g : ℕ → Readout A ℝ m N j ρ) (P : Sensor A 0 L)

local notation "Y" => h.plan.panel h.interior P
local notation "U" => h.inside hi.le (f i) (g i)
local notation "V" => h.outside hi.le (f i) (g i)
local notation "χ" => precision d.u
local notation "E" => d.u.γ*(8*d.D+1)*d.u.cap

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem measured_of_matrix
    (hD : TreeJet.Layout.budget m N ≤ D) (hη : d.η ≤ χ)
    (ht : Transferable K D j d.k d.r d.u.δ d.η Q)
    (hp : Transferable K D j d.k d.r d.u.γ d.η Q)
    (hs : StableLaw K D j d.k d.r χ d.η Q)
    (hl : Leg p d.book.unit (level F.ratio r i) (f i) (g i) d.D χ d.k d.r)
    (hm : ∀ z v, |M z v - Q.mass (((V) z).observed * ((U) v).observed)| ≤ χ)
    (hg : M * G = 1) (hu : Entries realNorm G 2) :
    Layout.gram Q U V * Arm.inverse (Layout.gram Q U V) = 1 ∧
    (h.system Q f g).Measured i (Y (i+1)).kernel (Y i).kernel d.k d.r d.u.δ d.u.γ E
      d.η d.u.cap d.u.H (Y i).region (Y (i+1)).region G U V := by
  have h₁ := h.column hi.le d.u hl
  have h₂ := h.row hi.le d.u hl
  obtain ⟨h₃,h₄⟩ := invert d.u h₁ h₂ (h.faithful hi.le (f i) (g i) hD hs) hη hm hg hu
  have hd : χ*(8*d.D+1)*d.u.cap ≤ E := by
    have hD₀ := zero_le_one.trans d.u.height
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (precision_le _) (by positivity))
      (zero_le_one.trans d.u.tuning.cap)
  have hs' : StableLaw K D j d.k d.r d.u.γ d.η Q := by
    intro I _ Y' t hn he y c hc hy
    exact (hs (P := Y') hn he y c hc hy).trans (add_le_add
      (mul_le_mul_of_nonneg_right (precision_le _) (Q.fare_nonneg ..)) le_rfl)
  refine ⟨h₃,h.plan.nested h.interior P hi.le,h.plan.passage h.interior P hi.le hD ht,?_,
    fun z => (h₁ z).relax hd,fun z => (h₂ z).relax hd,?_,?_,
    h.assigned hi.le (f i) (g i) P hD hp,h.remote hi.le (f i) (g i) P,
    h.stable hi.le (f i) (g i) P hD hs'⟩
  · intro z v
    change testNorm d.k d.r ((h.system Q f g).inverse i z v) ≤ 5 ∧
      testNorm d.k d.r ((h.system Q f g).inverse i z v - PowerSeries.C (G z v)) ≤ d.u.δ
    rw [h.system_inverse Q f g hi]
    exact h₄ z v
  · intro z
    exact ((h.system Q f g).single i _).trans (h.system_inside Q f g hi z)
  intro z
  exact ((h.system Q f g).single i _).trans (h.system_outside Q f g hi z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Context
