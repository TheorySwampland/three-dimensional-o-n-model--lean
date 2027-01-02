module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Raw.Reprice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Raw.Configured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Link

/-! The singleton construction takes one physical sample, one
registration model and one measured stride on the entire pressure path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Tower

open Filter
open scoped Topology Classical Ring
open Network Network.Flow
open Network.Eliminate (low Label averaged)
open Network.Flow.Slot (Mass dimension)
open Calibration.High (Supply)
open Mark (negative)
open Mark.Orbit (push)
open Critical (Spacing)
open Critical.Interaction (UnitTwoPoint)
open Atlas (Cell)
open Registration
open Registration.Arm (Anchor)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Equator.Rigid (normalizedKernel)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η θ : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {sp : Spectrum Q Δ}
    {F : Frame κ} {M : Model F} {K : ℝ} {s : Spacing}
    {n m b : ℕ} {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {C A : ℝ} {t : Grade.Raw l book θ C A Δ} {v : Table.Map X.F.Tone}

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "G" => N Graph
local notation "W" => Carrier.Common E
local notation "S" => sectionMap X sp
local notation "τ₀" => (X.m.a*X.F.ratio.val^3)
local notation "H" => Patch.sizeFee F book θ C M

def Columns (sp : Spectrum Q Δ) (book : Mark.Book κ) : Prop :=
  ∃ (p₀ : ℝ) (e : OrthonormalBasis κ ℝ (low Q Δ p₀))
    (c : κ → Label book.lo book.hi →₀ ℝ) (c' : κ → Mobius.Table.Outside →₀ ℝ),
    book.left = averaged sp.system sp.orthogonal e c ∧
      book.right = averaged sp.system sp.orthogonal e c'

structure Measurement (X : Supply κ Q Δ p d u η) (sp : Spectrum Q Δ)
    (M : Model F) (K : ℝ) (s : Spacing) (t : Grade.Raw l book θ C A Δ)
    (v : Table.Map X.F.Tone) (m b : ℕ) : Prop where
  configured : Patch.Raw.Configured M K s l book θ C A Δ
  size : 24 ≤ K
  guard : 64*M.guard ≤ F.ratio.val
  columns : Columns sp book
  record : Coupling.Raw.Record X t v
  inverse : ∀ y, (X.gram v)⁻¹ʳ y = t.D y
  height : dimension X.o η v = t.δ
  small : t.δ ∈ Set.Icc (0:ℝ) 2
  sign : Mark.Keeps t.L negative
  steps : (b:ℝ) = F.ratio.val^(m+1)

theorem measured (X : Supply κ Q Δ p d u η) (sp : Spectrum Q Δ)
    (hc : Patch.Raw.Configured M K s l book θ C A Δ)
    (hk : 24 ≤ K) (hg : 64*M.guard ≤ F.ratio.val) (hw : Columns sp book)
    (he : (b:ℝ) = X.F.ratio.val^(m+1)) :
    ∀ᶠ v in 𝓝 X.base, ∀ (t : Grade.Raw l book θ C A Δ),
      Coupling.Raw.Record X t v → UnitTwoPoint t.K t.δ → Mark.Keeps t.L negative →
      Measurement X sp M K s t v m b := by
  have ht := X.gauge.dimension_analytic.continuousAt.tendsto
  rw [X.gauge.height] at ht
  filter_upwards [Coupling.Raw.Record.inverse (l := l) (book := book) (θ := θ) (C := C) (A := A) X,
    Coupling.Raw.Record.dimension (l := l) (book := book) (θ := θ) (C := C) (A := A) X,
    ht.eventually (Icc_mem_nhds sp.positive (sp.small.trans one_lt_two))]
    with v h₁ h₂ h₃ t r hu hs
  have hd := h₂ t r hu
  rw [hd] at h₃
  exact ⟨hc,hk,hg,hw,r,h₁ t r,hd,h₃,hs,by rw [r.ratio,he]⟩

end Coupling.Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
