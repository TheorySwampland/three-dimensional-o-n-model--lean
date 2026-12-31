module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Reading.Energy

/-! The translated charts agree on each reading. This gives a
single fixed energy for all microscopic redraw tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Reading

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (width index center)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (child combine offset index_iff child_mem)
open Reflect.Trial (rungAt rung_centered)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

open Stress.Fixed.Gap.Report (Test)
open Growth.Private (Volume)

variable {A U : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] {m L : ℕ} {ν : ProbabilityMeasure Ω} {P : Sensor A 0 L}
    {p : Reference.Letters A} {κ δ : ℝ}

variable [Nonempty A] {a : Volume ν A U m} {v : Site} {n R u ℓ : ℕ}
    {h : Reported ν p P κ δ} {W : Site → Word A m → ℝ}

theorem realize (b : Tilt.Field (a.seed (readings a h W)) v R u L)
    (hν : b.ν = ν) (hP : b.P = P) (hw : ∀ i, b.W i = W (v+i))
    (hs : ∀ q, b.spin q = shift m L v q.1)
    (hl : 3 ≤ ℓ) (hn : n ≤ R) (hr : combine n m + (ℓ+1+7) ≤ combine R m) :
    b.Realizes n ℓ := by
  intro i hi
  refine .of_forall fun q => ?_
  rw [hν,hP,hw,hs,reads a h W (v+i) hl,energy]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun d _ => ?_)
  · rw [Carrier.extend,dite_eq_left (Critical.Cut.box_subset hn hi)]
    rfl
  · have hd : child m i d ∈ box (combine n m) := by
      rw [← index_iff,Block.mem_tile.mp (child_mem _ _ _)]
      exact hi
    exact translated (a.seed (readings a h W)).report v i q q.1 d h
      (Reflect.Trial.window_box hd hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Reading
end
