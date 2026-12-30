module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Stable.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Rate.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Rate.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Wall.Bounds

/-! Uniform parameters and the two ways of measuring a single side of the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open MeasureTheory Reference Carrier
open NonGaussian Stress.Fixed Critical
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band
open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Spin (cellValue)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)

local notation "Ω" => SpinConfiguration 2
local notation "moveBox" => StatisticalMechanics.move

/-- Constants held fixed over all stages and both chains. -/
structure Parameters where
  ν : ProbabilityMeasure Ω
  b : ℝ
  g : ℝ
  a : ℝ
  J : ℝ
  c : ℝ
  κ : ℝ
  H : ℝ
  K : ℝ
  C : ℝ
  d : ℝ
  n : ℕ
  start : ℕ
  free : IsFreeBoundaryState betaChi ν
  cuts : Wall.Cuts ν H
  rates : Rates b g a J c κ H K C d n
  shell : ∀ {U : ℝ}, 0 ≤ U → ∀ {r h L : ℕ} {X : Observable}, start ≤ r →
    2*r ≤ h → h ≤ L → (h:ℝ)/L ≤ d^c → Wall.Local 0 r X → (∀ σ, X σ ≤ 1) →
    Shell.mirror ν X h ≤ d^(6*g)*U + d^(a/3) → Wall.cost 0 L X ≤ d^(5*g)*U + d^(a/4)

abbrev Price (A : Type) := ℕ → ((Site → A) → ℝ) → ℝ

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℓ M : ℕ}

def physical (P : Sensor A 0 ℓ) : Price A := fun s f => Wall.cost 0 (width ℓ*s) (cellValue P f)

def stationary (p : Letters A) : Price A := fun _ => expect p

/-- A side uses the free wall of its physical sensor or the actual
probability of a stationary alarm. -/
inductive Side (v : Parameters) (β : Group3 →* Equiv.Perm A) (p : Letters A) : Price A → Prop
  | actual {ℓ : ℕ} {P : Sensor A 0 ℓ} {κ δ : ℝ} (hp : Reported v.ν p P κ δ)
      (hc : Spin.Covariant β (reader P)) (hℓ : v.start ≤ ℓ)
      (hs : Wall.Scales v.ν ℓ v.n v.b v.d v.K) : Side v β p (physical P)
  | fixed (hh : Homogeneous p) (hr : Reflected p β)
      (hs : Separated p v.d v.c v.J) : Side v β p (stationary p)

/-- The first law is the fine one. They are linked by the same
positive terminal rule that is used on the other side. -/
inductive Link (v : Parameters) (T : Site → Word A M → Law A)
    (p q : Letters A) : Price A → Price A → Prop
  | actual {ℓ ℓ' : ℕ} {P : Sensor A 0 ℓ} {Q : Sensor A 0 ℓ'} {κ δ κ' δ' : ℝ}
      (hp : Reported v.ν p P κ δ) (hq : Reported v.ν q Q κ' δ')
      (he : Q.read = (Tree.one P M T).output.read) (hw : width ℓ' = width ℓ*width M)
      (hs : Wall.Scales v.ν ℓ v.n v.b v.d v.K) :
      Link v T p q (physical P) (physical Q)
  | fixed (he : Carries T p q) (hs : Separated p v.d v.c v.J) :
      Link v T p q (stationary p) (stationary q)

variable {v : Parameters} {T : Site → Word A M → Law A} {p q : Letters A} {u w : Price A}

theorem Link.carries (h : Link v T p q u w) : Carries T p q := by
  cases h with
  | actual hp hq he _ _ => exact Carries.actual he hp hq
  | fixed he _ => exact he

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
