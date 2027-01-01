module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.RemoteRead
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.StableMap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Lifted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.ClearFrame

/-! A single bounded section works for all sectors of each realized branch. Its norm and probe cost are selected before the input graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
open Selection.Network Selection.Network.Flow
open Selection.Network.Eliminate (low Label averaged realize bandTurn bandTurn_apply bandTurn_mul)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixed sector action action_flow action_starProjection)
open Recovery.Letter.Restart.Symmetry (Group3)
open Coordinate (chart)
open Grade.Fixed (includeBand reduceBand)
open scoped RealInnerProductSpace Classical

namespace Price

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ P p : ℝ}
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ P))
local notation "L" => low Q Δ p
local notation "Z" => sector sp.system sp.orthogonal p
local notation "turn" => bandTurn sp.system sp.orthogonal

open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Acceleration.Menu (target onto)
open Acceleration (motion motion_read)
open Stress.Insertion.Radial (UnitRadius)
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {u d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Calibration.High.Supply κ Q Δ p d u η)

open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Selection.Network.Eliminate (realize_turn)
open Mark.Group.Band (covariant_front)
open Mobius.Table (Outside)
open Coordinate (synth)

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {a b C z : ℝ} {r β n : ℕ}
    {u₀ : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {c₀ : κ → Label a b →₀ ℝ} {d₀ : κ → Outside →₀ ℝ}
    (t : Grade.Template sp e u₀ y a b C β n c₀ d₀ z)
    (he : X.F.ends = t.book.ends)
include he

open Filter
open scoped Topology
open Acceleration.Menu
open Selection.Network.Flow.Slot (Room Mass scale)
open Selection.Letter.Period.Magnetic.Recovery (reprice)
open Selection.Letter.Period.Magnetic.Recovery.Full (Open)
open Calibration.Gap.Column (sharpen shorter open_slot)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {A : Type} [Fintype A] {σ r₀ : ℝ} {θ : Wide} {j i m : ℕ}
    {ε H : ℝ} {ω : Group3 →* Equiv.Perm A}
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Acceleration (level)
open Recovery.Letter.Restart.Symmetry (bits)

theorem stationary (hd : 3 ≤ d) (hfree : freeBook sp e c₀)
    {b₀ w : ℕ} (hβ : X.F.period = width b₀)
    (hg : Supply.Gap σ Q Δ d) (k : ℕ) (hw : η.val ≤ θ.val) (hθ : θ.val ≤ 1/10)
    (hr : (scale X.F w).val ≤ 1/6) (ρ : Group3 →* Equiv.Perm A)
    (hε : 0 < ε) (hH : 0 < H) :
    let P₀ := X.atWidth θ hθ
    let R := P₀.replacement hg sp k
    let mark := Recovery.Letter.Tag.mark (A := A)
    ∃ j i, ∃ C ≥ (1:ℝ), ∃ D : ℕ → ℝ, ∀ᶠ l in atTop, i < l+w ∧
      ∀ (Y : A × Recovery.Letter.Tag.Bits → Mass X.F u)
        (hy : ‖Y‖ ≤ H) (ht : ε ≤ |R.scalar mark R.base Y|),
        let y := Acceleration.Menu.fixed R mark hg.positive hε hH Y hy ht
        ColorRead P₀.h X.o (y.vector j i 0 (l+w-i)) →
          ∃ z : Column X y P₀.h hw (scale X.F w).val (level X b₀ l) j i 0 (l+w-i) C (D l),
            Exact sp X y P₀.h hw z (bits ρ) ∧ Lifted sp X y P₀.h hw z := by
  intro P₀ R mark
  have hr₀ : ClearAt X.F (scale X.F w).val :=
    free_frame (d := averaged sp.system sp.orthogonal e d₀)
      (δ := Δ) (τ := t.frame.ends.unit) hfree he hβ w
  obtain ⟨j,i,hs⟩ := exists_size X.h.fit (scale X.F w).property hr
  have hc := sharpen X.h hs
  have hu := sharpen X.h hc
  have ht := (tendsto_sub_atTop_nat (i+2)).comp (tendsto_add_atTop_nat w)
  obtain ⟨C,hC,h⟩ := supported sp X P₀.h hu hw (sector_section sp e X t he j)
    (R := R) (P₀.leg sp hg k) (level_limit X hβ) ht mark ε H
  have hf {v : ℕ} (h₀ : Size X.F (scale X.F w).val j v) :
      ∀ᶠ l in atTop, ∀ a, Fits X.F u (scale X.F w).val (level X b₀ l) j v (X.F.ends.inner a) :=
    eventually_all.mpr fun a => h₀.fits X.h.lower X.h.upper
      (level_limit X hβ) (X.h.fit.inner a) (X.h.fit.low a)
  refine ⟨j,i+2,C,hC,fun l => probeCost R mark ε j (i+2) (l+w-(i+2))*C,?_⟩
  filter_upwards [h,hf hs,hf hc,hf hu,eventually_gt_atTop (i+2)] with l hl h₁ h₂ h₃ he'
  refine ⟨by omega,?_⟩
  intro Y hy ha y hv
  have hY : Bounded R mark ε H Y := ⟨hg.positive,hε,hH,ha,hy⟩
  have hv' := hv.reprice (h := X.h) hw ((X.stable η).trans (X.stable θ).symm)
  have hx := stable_map sp e X t he hd y P₀.h hw hu hr₀ h₃
    (fun l => opened X _ (h₁ l) (h₂ l) (h₃ l)) hv'
  obtain ⟨U,hU,hG,hq,hf'⟩ := hl Y hY hx
  exact lifted_section sp X y P₀.h hu hw hr₀ (natural y rfl ρ) h₃
    (cost_constant X hY P₀.h _ _ _ _ _) U hU hG hq hf'

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
