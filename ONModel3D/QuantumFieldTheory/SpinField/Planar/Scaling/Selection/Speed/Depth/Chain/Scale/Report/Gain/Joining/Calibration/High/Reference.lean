module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Sheet

/-! Assemble the finite forward lift on the weighted reference sheet.
Its low coordinates use the same radial projection as the templates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Critical Network Network.Flow Network.Flow.Slot
open Network.Eliminate (low)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius.Table (Kit)
open Network.Flow.Joint.Change (exterior)

variable {Q : FieldLaw 2} {Δ p q d a γ u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {η : Wide} {N : Tuning κ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ}
    {g : space Q Δ →L[ℝ] κ → ℝ} {D : Block κ}

local notation "K" => normalizedKernel Q
local notation "B" => F.ratio.val
local notation "W" => low Q Δ p

def profile (s : Spectrum Q Δ) (h : Room F u η γ) (c : Placement F u)
    (z : Realization F N (normalizedKernel Q) Δ k f g D)
    (ha : 0 < a) (hB : 1 < B) (hq : 0 ≤ q)
    (hp : low Q Δ p = low Q Δ d) (he : low Q Δ q = low Q Δ p)
    (hr : B^d < a*γ) (hr' : a*γ < B^q)
    (h₀ : Mobius.Table.value K 1 = 1)
    (hb : Paid K Δ k F.protect B F.cost a)
    (hc : Flow.Control (radial K Δ B) f g D (a*γ))
    (e : (W) →L[ℝ] κ → ℝ) (hf : ∀ y, (W).orthogonalProjectionOnto (f (e y)) = y) :
    Panel h c (space Q Δ) (W) := by
  let o := sheet F.period z.sound F.cost_pos hb
  have hv : Steady F.cost F.period_pos o (weight a (Flow.reference K Δ k F.protect B)) :=
    steady z.sound F.cost_pos hb F.period_gt h₀
  exact {
    t := radial K Δ B
    f := f
    g := g
    D := D
    a := a
    L := a*γ
    α := B^d/(a*γ)
    β := a*γ/B^q
    π := (W).orthogonalProjectionOnto
    i := (W).subtypeL
    embed := e
    r := exterior F h o (F.slice o η.width)
    v := table a o η (F.slice o η.width)
    positive := ha
    radius := le_rfl
    project := hf
    retract := (W).orthogonalProjectionOnto_mem_subspace_eq_self
    injective := Subtype.val_injective
    control := hc
    split := radial_split s.system hB hq hp he hr hr'
    direct := table_direct z hv η
    ladder := table_ladder z hv η
    read := table_read z hv h c
    unit := radial_unit s hB hq (he.trans hp) hr hr'
  }

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
