module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Quotient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Installed

/-! A fixed observation converges under the calibrated rules without choosing an extra approximating experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Cylinder

open Finset Filter Reference Carrier MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent group)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Calibration (Adjustment)
open Translation (Tilt Positive)
open scoped Classical Topology

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r M N : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {hc : Meet.Mixing.Interior K} {δ F H : ℝ} {R : Adjustment A E m r}
    {cap : Experiment.Capacity hc F δ H} {p : Law A}
    {ι : Type} {l : Filter ι}
    (e : Experiment.Installed cap R p β M l)

local notation "L" => (fun i => rule (e.series.interior i) 0)

def read (P : ℕ → Site → Word A m → Law A) (g : Word A N → ℝ) :
    ∀ i : ℕ, Word A (window m N i) → ℝ
  | 0 => g
  | k+1 => fun x => (Growth.update P 0 k (group A N (extent m k) x)).mean g

variable [Nonempty A]

theorem spatial_limit (i k : ℕ) (z : Site) (u : Word A (extent m k)) (y : A) :
    Tendsto (fun j => (Growth.spatial (e.rules j) i k z u).mass y) l
      (𝓝 ((Growth.stack L i k u).mass y)) := by
  induction k generalizing z y with
  | zero => exact e.calibrated i z u y
  | succ k ih =>
    let u' := group A m (extent m k) u
    refine tendsto_finsetSum univ fun v _ => Tendsto.mul ?_ (e.calibrated (i+k+1) z v y)
    exact tendsto_finsetProd univ fun a _ =>
      ih (Recovery.Layer.Band.Tree.child m z a) (u' a) (v a)

theorem limit (g : Word A N → ℝ) (i : ℕ) (x : Word A (window m N i)) :
    Tendsto (fun j => read (e.rules j) g i x) l (𝓝 (frozen L g i x)) := by
  cases i with
  | zero => exact tendsto_const_nhds
  | succ k =>
    let z := group A N (extent m k) x
    refine tendsto_finsetSum univ fun y _ => Tendsto.mul_const (g y) ?_
    exact tendsto_finsetProd univ fun a _ => spatial_limit e 0 k a.val (z a) (y a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Cylinder
end
