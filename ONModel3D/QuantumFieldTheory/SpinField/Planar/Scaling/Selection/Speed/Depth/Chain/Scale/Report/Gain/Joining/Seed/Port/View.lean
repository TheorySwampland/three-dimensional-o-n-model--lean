module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Barrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Prediction

/-! Apply the same real reading to the local increment and to each
cell of an overlapping long chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

open NonGaussian Carrier
open Joining.Experiment (Layout Rows Prices)
open Recovery.Layer.Band.Tree (combine group)
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)

variable {A U : Type} [Nonempty A] [Nonempty U] {m R L : ℕ} {v : Site}
    {Γ : Finset Site} {D : Layout m}


open UniqueCFT.Report (Law)
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ν : ProbabilityMeasure Ω} {ρ : Tier.Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Balance.Book (Word A m) U}
    {q : Reference.Letters A} {κ δ : ℝ} {P : Sensor A 0 L}
    (hν : IsFreeBoundaryState betaChi ν) (r : Rows D A)
    (t : Balance.Track A ρ J b G) (p : Prices D A)
    (hp : Reported ν q P κ δ)
    {Y : Type} {d : Word (Word A m) R → Y} {u : Site} {n : ℕ}
    {ε : ℝ}
local notation "vol" => (r.volume t p hν)
local notation "e" => (Growth.Private.Volume.seed (vol) (Reading.readings (vol) hp (Extract.logWeight p)))

theorem previous (hn : 6*(m+9) ≤ n)
    (hc : Control D (vol).weight L n (width m • v) ε) :
    Barrier (e).μ.toMeasure (Seed.read (e).report v (n+1)) ((e).law v (n+1))
      drop ((e).energy v n) ε :=
  barrier hν r t p hp hn (fun _ _ he => he) hc

theorem long {ℓ : ℕ} (hl : 6*(m+9) ≤ 3*ℓ) (hr : n+3*ℓ ≤ R)
    (hc : ∀ i ∈ box n, Control D (vol).weight L (3*ℓ) (width m • (v+i)) ε) :
    Angle.Chart.Screen (e) v R n ℓ ε := by
  intro i hi
  refine barrier hν r t p hp hl ?_ (hc i hi)
  intro x y he
  rw [← read_inside (Reflect.Trial.window_box hi hr) D.input v x,← read_inside (Reflect.Trial.window_box hi hr) D.input v y]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
