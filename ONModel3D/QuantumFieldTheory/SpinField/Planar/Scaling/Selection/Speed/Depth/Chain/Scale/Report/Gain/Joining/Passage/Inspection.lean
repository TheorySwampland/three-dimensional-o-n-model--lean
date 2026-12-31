module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Process
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Scale

/-! The limit of the unaveraged private records is a single stationary
record. It retains the same depth, exponents, floors and disclosure order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open History (Stage Matches predicted)
open Carrier.Contact (Words Follows)
open Carrier.Balance (Book Track NormLE)
open Joining.Projection (Certified Bounds forcing)
open Real (exp)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m j k M C₀ L₀ k₀ : ℕ} {a : Bounds} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {r : Tier.Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {q : Letters A} {W : Hilbert q} {d D c C K₀ c₀ : ℝ}

open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Tier (average Symmetric)

variable {β : Group3 →* Equiv.Perm A}

open Joining.Projection (Inspected common)

variable {κ δ : ℝ}

theorem Process.stationary (hκ : 0 < κ) (hδ : 0 < δ) (hd : 0 < d) (hD : 0 < D)
    (x : Process β (common j L₀ hκ hδ hd hD) t s)
    (hi : ∀ᶠ i in atTop, Inspected (x.strict i) (History.retarget t (rule (x.interior i) 0))
      b s j L₀ d D)
    (hw : Words atTop x.law q) (hc' : Approaches atTop x.interior hc)
    (hr : r.kernel = rule hc 0) (hh : Homogeneous q) (hq : Trace.Strict q)
    (hl : Lower q κ) (hf : K.push q = q) :
    Certified (common j L₀ hκ hδ hd hD) hq hq (rule hc 0) J b s := by
  have hu (w : Word A m) (y : A) :
      Tendsto (fun i => (rule (x.interior i) 0 w).mass y) atTop (𝓝 ((r.kernel w).mass y)) := by
    rw [hr]
    exact hc' w y
  have hv := History.retarget_limit (J := fun i => rule (x.interior i) 0) t hu
  have hg : Inspected hq J b s j L₀ d D :=
    Inspected.limit (hv := x.strict) (H := fun i => History.retarget t (rule (x.interior i) 0))
      hw hv hi
  refine hg.certified hκ hδ hd hD hh hh hl (fun w u => ?_) (x.fit 0).disclosure
    (Tile.of_push hc hf hq hq) ?_
  · exact ge_of_tendsto (hv w u) (.of_forall fun i => (x.fit i).privateFloor w u)
  rw [← hr]
  exact t.channel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
