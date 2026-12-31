module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Block.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Sample.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Volume
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Separate the full private spin experiment at the leaves of a
translated chart. All higher private rows have been integrated out. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Extract

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine group grouped grouped_mass child)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed (IsBoundedObservable)
open Joining.Experiment (Layout Rows Prices)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {m L R : ℕ} {v : Site} {D : Layout m}
    {P : Sensor A 0 L}
variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Balance.Book (Word A m) U}
    {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    (r : Rows D A) (t : Balance.Track A ρ J b G) (p : Prices D A)

local instance (priority := 2000) indexDecidable (D : Layout m) : DecidableEq D.Index :=
  fun x y => Classical.propDecidable (x = y)

local notation "a₀" => Joining.Experiment.Rows.volume r t p hν

def normalizer := ∫ z, (a₀).tilt.factor z ∂(a₀).base.law

local notation "c₀" => normalizer hν r t p

private def leafPay {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
    (e : I ↪ J) (W : J → B → ℝ) (x : I → B) (c a : ℝ) (y : J → B) :=
  (∏ j, W j (y j)) / c * (if y ∘ e = x then a else 0)

private theorem leafPay_mean {I J B : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype B]
    (e : I ↪ J) (P : J → Law B) (W : J → B → ℝ) (x : I → B) (c a : ℝ) :
    (Law.array P).mean (leafPay e W x c a) =
      ((∏ j ∈ outside e, (P j).mean (W j))/c) *
        (∏ i, W (e i) (x i)) * (∏ i, (P (e i)).mass (x i)) * a :=
  scaled e P W x c a

private def localPay (h : Plane r P v R) (x : Word (Word A m) R) (C c : ℝ) :=
  leafPay (place h.room) p.factor x c C

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem local_eq (h : Plane r P v R) (x : Word (Word A m) R) (C c : ℝ)
    {X : Type} (g : X → Site → Word A m) (w : X) :
    p.value (g w) / c * (if Seed.read g v R w = x then C else 0) =
      localPay r p h x C c (D.leaf.restrict (g w)) := by
  unfold localPay leafPay
  have he : Seed.read g v R w = (D.leaf.restrict (g w)) ∘ place h.room := funext fun _ => rfl
  by_cases hy : Seed.read g v R w = x
  · rw [ite_eq_left hy,ite_eq_left (he.symm.trans hy)]
    rfl
  have hn : (D.leaf.restrict (g w)) ∘ place h.room ≠ x := fun h => hy (he.trans h)
  rw [ite_eq_right hy,ite_eq_right hn,mul_zero,mul_zero]

set_option maxHeartbeats 600000 in
omit [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem leaf_mean (h : Plane r P v R) (σ : Ω) (x : Word (Word A m) R) (C c : ℝ) :
    (Law.array (cell r σ)).mean (localPay r p h x C c) =
      outer r p (place h.room) c σ *
        Real.exp (Angle.tilt (fun z => logWeight p (v+z)) R x) *
        P.weight (Angle.flat x) (Reading.shift m L v σ) * C := by
  refine (leafPay_mean (place h.room) (cell r σ) p.factor x c C).trans ?_
  rw [h.word_mass,h.word_factor]
  rfl

set_option maxHeartbeats 600000 in
private theorem reduced (h : Plane r P v R) (σ : Ω) (x : Word (Word A m) R) (C c : ℝ) :
    ((r.book t).law (LayerBridge.Exterior.read D.region σ)).mean (fun w =>
      p.value (D.input w) / c *
        (if Seed.read D.input v R w = x then C else 0)) =
      outer r p (place h.room) c σ *
        Real.exp (Angle.tilt (fun z => logWeight p (v+z)) R x) *
        P.weight (Angle.flat x) (Reading.shift m L v σ) * C :=
  (congrArg ((r.book t).law (LayerBridge.Exterior.read D.region σ)).mean
    (funext (local_eq r p h x C c (D.input (B := A) (U := U))))).trans
      ((r.mean t (localPay r p h x C c) (LayerBridge.Exterior.read D.region σ)).trans
        (leaf_mean r p h σ x C c))

set_option maxHeartbeats 1400000 in
theorem conditional (h : Plane r P v R) (σ : Ω) (x : Word (Word A m) R) (C : ℝ) :
    ((a₀).book.law (LayerBridge.Exterior.read (a₀).region σ)).mean (fun w =>
      (a₀).tilt.factor (Sample.tape (a₀).region (σ,w)) / c₀ *
        (if Seed.read (a₀).input v R w = x then C else 0)) =
      outer r p (place h.room) c₀ σ *
        Real.exp (Angle.tilt (fun z => logWeight p (v+z)) R x) *
        P.weight (Angle.flat x) (Reading.shift m L v σ) * C := by
  exact reduced r t p h σ x C c₀

def exterior (h : Plane r P v R) (σ : Ω) :=
  outer r p (place h.room) c₀ (reverse m L v σ)

theorem exterior_pos (h : Plane r P v R) (σ : Ω) : 0 < exterior hν r t p h σ :=
  outer_pos _ _ _ ((a₀).tilt.mean_pos (a₀).base) _

theorem exterior_bounded (h : Plane r P v R) : IsBoundedObservable (exterior hν r t p h) := by
  obtain ⟨hs,B,hB⟩ := outer_bounded r p (place h.room) ((a₀).tilt.mean_pos (a₀).base)
  exact ⟨hs.comp (StatisticalMechanics.continuous_shift _).measurable,B,fun _ => hB _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Extract
end
