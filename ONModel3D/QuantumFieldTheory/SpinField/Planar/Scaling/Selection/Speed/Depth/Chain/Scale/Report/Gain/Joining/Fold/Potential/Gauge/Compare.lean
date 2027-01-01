module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Gauge.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Trim.Stem
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Physical

/-! Compare one child position at consecutive radii and after translating the coarse observation by one step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical


open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Taylor (table)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Actual.Update.Ring
open Real (exp)
local notation "Ω" => SpinConfiguration 2


namespace Gauge

open Actual.Update
open Actual.Ancestor.Marginal.Trim (stem stem_cut bud_read)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Recovery.Layer.Band.Tree (grouped)
local notation "τ" => StatisticalMechanics.move
variable {A U : Type} {m N s d k : ℕ} {u : Site} {P : Precision}
    {δ D c C ρ : ℝ} {ν : ProbabilityMeasure Ω}

def sample [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    (hq : ∀ S x, 0 < entries q S x) (d : ℕ) (H : Layers A) (i : ↥(box m))
    (V : Layers A) (s : ℕ) :=
  vary hc hq s d (fun _ => H) (stem {i} V s)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {T : Route A (Word A m)} {J : Word A m → Law U} {β : U → A}
    {G : Book (Word A m) U} {H V : Layers A}
    (t : Track A T J β G) (ht : T.kernel = Meet.Terminal.rule hc 0)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

include t ht in
theorem compare (a : Ready P m d k s δ D c C ρ)
    (hh : Homogeneous q) (hp : K.push q = z)
    (hk : 0 < k) (hd : 0 < δ) (hc' : 0 < c) (hC : 0 ≤ C)
    (hb : Display (blockTable q hq m) J β hz c C)
    (hf : Decays q (input d k) δ D H) (hv : Decays q (input d k) δ D V)
    (i : ↥(box m)) (hs : 1 ≤ s) :
    Moment (table z hz (box (s+1))) k (exp (-(ρ*s)))
      (fun x => sample hc hq d H i V (s+1) x -
        sample hc hq d H i V s (extract (Nat.le_succ s) x)) ∧
    ∀ (u : ↥(box 1)) (h : τ u.val (box s) ⊆ box (2*s)),
      Moment (table z hz (box (2*s))) k (exp (-(ρ*s)))
        (fun x => vary hc hq (2*s) d (fun _ => H)
          (stem {i} V s ∘ crop (block_place h m)) x - sample hc hq d H i V s (crop h x)) := by
  have he : input d k = (P.reserve+1)*Fibre.order d k := by rw [input,a.exact]
  rw [he] at hf hv
  have h₀ := cover_start d s
  have h₁ := radius_le (Actual.Update.Ring.start d s) d
  have hr : Actual.Update.Ring.start d s ≤ s := by unfold cover at h₀; omega
  have h₃ := a.panel.lower (combine_mono m (by omega : s+1 ≤ 2*s))
  have h₄ := h₃.lower (combine_mono m (Nat.le_succ s))
  have hv' := stem_cut hq J hh (Fibre.order_pos d hk) hd a.large hv a.tail hr h₄ {i}
  have hg := bud_read (U := U) {i} P V hr
  constructor
  · have hx := stem_cut hq J hh (Fibre.order_pos d hk) hd a.large hv a.tail
      (hr.trans (Nat.le_succ s)) h₃ {i}
    exact (Actual.Update.Ring.compare t ht hq hz hh hp hk hd a.large hf a.tail (Nat.le_succ s)
      a.guard h₀ h₃ a.budget (a.shields hb hc' hC _) (a.shields hb hc' hC _)
      hx hv' hg).mono a.error
  intro u h
  have hl : 4*1 ≤ Actual.Update.Ring.start d s := le_trans (by decide) a.guard
  have ht' := Translate.shields hb hc' hC a.guard hl a.shield
  exact (Translate.compare t ht hq hz hh hp hk hd a.large hf a.tail h u.property hl
    a.guard h₀ a.panel a.budget (ht' _) (ht' _) hv' hg).mono a.error

end Gauge


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
