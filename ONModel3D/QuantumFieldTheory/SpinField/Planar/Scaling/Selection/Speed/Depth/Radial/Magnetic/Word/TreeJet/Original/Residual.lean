module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Conditional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identify the original centered signal on each fixed phase with the
finite conditional predictor, with both supports in their measured boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

open Critical MeasureTheory NonGaussian Stress.Fixed
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Chain.Scale.Report.Gain.Carrier (reader)
open Meet.Mixing.Private (observe array)
open UniqueCFT.Report (Reads Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {L m : ℕ}
    {S : Finset Site} {D E : Set Site} {ν : ProbabilityMeasure Ω}
    (Y : Kernel (↥S → A) I) (P : Sensor A 0 L)

open Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width center region)
open Recovery.Layer.Band.Tree (combine extent iterate)
open Recovery.Layer.Band (domain)
open Meet.Terminal (rule)
open StatisticalMechanics (shift)
open Layout (bias cell depth origin reach hub)
variable [MeasurableSpace A] [MeasurableSingletonClass A] {K : Channel (width m) A}
    {u p y : Site} {t H d j r : ℕ}

namespace Entry

open Meet.Reading

variable (hc : Meet.Mixing.Interior K) (hr : Repeated L P.read)
    (q : support K (Layout.report m j d p) ⊆ S)
    {V : Kernel (↥S → A) J}
    (hv : V.Uses ↑(Layout.inner m j d p))
    (M : Model (↥S → A)) (hm : ∀ x, M.base x = entries ((reader P).draw ν) S x)

local notation "Q" => Recovery.Layer.Band.Tree.output (iterate (rule hc) P (Layout.depth m j d))
local notation "E₀" => Survey.position (Layout.origin m j d p) (Layout.reach m j d)
local notation "U" => sample K (Layout.report m j d p) q
local notation "O" => Output A (Layout.report m j d p)

include P in
omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem sample_positive {r : Ring} (h : support K r ⊆ S) (i : Output A r) :
    0 < M.charge (sample K r h) i := by
  have := (P.read (Stress.Fixed.exterior 0) 0).nonempty
  exact sum_pos (fun x _ => mul_pos (M.positive x) (Law.positive _ i)) univ_nonempty

include hr hv hm in
theorem residual_interior (hν : IsFreeBoundaryState betaChi ν) (h : Layout.Room m j d)
    (ha : Layout.Aligned L d r p y)
    {f : J → ℝ} (hf : ∀ l, |f l| ≤ 1) :
    Transfer.Interior E₀ ν Q (Layout.bias m j d L p y)
      (fun i => V.value P (M.fluctuation U V f i) ∘ StatisticalMechanics.shift (-y)) r := by
  refine interior P hc hr q hv hν h ha _ (fun i => M.fluctuation_le U V hf i
    (sample_positive P M q i)) ?_
  intro i
  have he := M.fluctuation_zero U V f i (sample_positive P M q i)
  simpa only [Model.mass,hm,Meet.Mixing.mean] using he

include hr hv hm in
theorem prediction_interior (hν : IsFreeBoundaryState betaChi ν) (h : Layout.Room m j d)
    (ha : Layout.Aligned L d r p y)
    {f : J → ℝ} (hf : ∀ l, |f l| ≤ 1) :
    Transfer.Interior E₀ ν Q (Layout.bias m j d L p y)
      (fun i σ => V.value P f (StatisticalMechanics.shift (-y) σ) -
        ∑ l, M.conditional U V i l * f l) r := by
  have hh := residual_interior P hc hr q hv M hm hν h ha hf
  simpa only [Function.comp_def,Model.fluctuation,Kernel.value,mul_sub,sum_sub_distrib,
    ← sum_mul,V.obs_total,one_mul] using hh

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
