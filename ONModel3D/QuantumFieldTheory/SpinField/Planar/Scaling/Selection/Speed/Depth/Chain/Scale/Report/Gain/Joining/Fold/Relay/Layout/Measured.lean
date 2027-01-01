module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Housing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Matrix

/-! Identify the real inverse with the original wall gate. The
substitution error is obtained from a physical column and a shell
estimate on the same inner support. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Context

open Critical Reference Network TreeJet WordJet NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Letter (Sensor)
open Network.Eliminate (low)
open Network.Eliminate.Wall (Test Outer)
open scoped Classical Matrix

attribute [local instance] Panel.finite

variable {A κ : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype κ] [DecidableEq κ] {m N j B n i L D : ℕ} {R ρ r : Spacing} {ε : ℝ}
    {K : Channel (width m) A} {F : Flow.Frame κ} {p : Site}
    {Q : Model (↥(domain m j) → A)} {Λ : FieldLaw 2} {Δ ℓ₀ δ A₀ C b₀ : ℝ}
    [FiniteDimensional ℝ (low Λ Δ ℓ₀)] {e : OrthonormalBasis κ ℝ (low Λ Δ ℓ₀)}
    (d : Fee κ) (h : Context K N j B n p R ρ F d.book ε r) (hi : i < n)
    (f : ℕ → Readout A Direction m N j ρ) (g : ℕ → Readout A ℝ m N j ρ) (P : Sensor A 0 L)

local notation "Y" => h.plan.panel h.interior P
local notation "U" => h.inside hi.le (f i) (g i)
local notation "V" => h.outside hi.le (f i) (g i)
local notation "χ" => precision d.u
local notation "E" => d.u.γ*(8*d.D+1)*d.u.cap
local notation "w" => Layout.wall L B R r i

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem measured {F₀ : κ → Test w} {G₀ : κ → Outer}
    (hD : TreeJet.Layout.budget m N ≤ D) (hη : d.η ≤ χ)
    (ht : Transferable K D j d.k d.r d.u.δ d.η Q)
    (hp : Transferable K D j d.k d.r d.u.γ d.η Q)
    (hs : StableLaw K D j d.k d.r χ d.η Q)
    (hl : Leg p d.book.unit (level F.ratio r i) (f i) (g i) d.D χ d.k d.r)
    (hν : IsFreeBoundaryState betaChi d.ν) (hm : TreeJet.Measured P d.ν Q)
    (ha : Relative.Accuracy d.ν P (center 0 L p) F₀ G₀ U V δ)
    (he : Height.Effective e d.ν A₀ C b₀ B w F₀ G₀)
    (hc : 0 ≤ C) (hd : (2*C+1)*δ + δ*(A₀+δ) ≤ χ) :
    Layout.gram Q U V * Arm.inverse (Layout.gram Q U V) = 1 ∧
    (h.system Q f g).Measured i (Y (i+1)).kernel (Y i).kernel d.k d.r d.u.δ d.u.γ E
      d.η d.u.cap d.u.H (Y i).region (Y (i+1)).region (Cut.Lattice.gate e d.ν F₀ G₀) U V := by
  refine h.measured_of_matrix d hi f g P hD hη ht hp hs hl (M := Cut.Lattice.gram d.ν F₀ G₀)
    ?_ (Cut.Lattice.gram_gate e _ _ he.unit) (Cut.Lattice.gate_entries e _ _ he.inverse)
  exact fun z v => (ha.gram he hc hν hm
    (h.rear_uses hi.le (f i) (g i)) (h.front_uses hi.le (f i) (g i))
    (h.front_housed hi.le (f i) (g i) P) z v).trans hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Context
