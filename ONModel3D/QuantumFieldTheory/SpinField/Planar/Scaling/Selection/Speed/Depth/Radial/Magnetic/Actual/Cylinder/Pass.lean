module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Vary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass the posterior on the large moving panel through a signed
row, reducing the identification to fixed-panel coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference
open Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Moment (size price)
open Meet.Restart.Layer (supported_regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Reverse (Test normAt lift)
open LocalTest (regular)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m k a n r : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {I : Type*} {l : Filter I} {p : I → Letters A} {s : I → ℕ}
    {U : Ultrafilter I} {C d : ℝ}

open Actual.Reverse (Row)
variable {F : ∀ i, Actual.Reverse.Row A (s i)} {g : Module.Dual ℝ (regular hk)}

open Actual.Update (Layers posterior)
open Actual.Update.Dual (Priced reading reading_apply)
open Actual.Update.Ring (Physical Step input span input_two input_le)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Actual.Reverse (mass)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ D B : ℝ}
    {p' : I → Letters A} {H : I → Layers A} {G : Layers A}

theorem pass (h : Base l p q) (hc : Meet.Mixing.Interior K) (hs : Tendsto s l atTop)
    (hu : Physical ν η) (hz : ∀ i S x, 0 < entries (p' i) S x)
    (he : ∀ᶠ i in l, Step ν hc (p i) (p' i) η)
    (u : ℕ) (hδ : 0 < δ) (hD : 0 < D) (hH : LayersLimit l H G)
    (hv : ∀ᶠ i in l, Decays (p i) (input u k) δ D (H i))
    (hF : Realizes l F g) (hk' : 0 < k) (hB : 0 ≤ B)
    (hP : ∀ᶠ i in l, Update.Dual.Priced (p' i) k a B (F i))
    (f : Test A n) {z : ℝ}
    (hx : ∀ ε > (0:ℝ), ∀ᶠ M : ℕ in atTop, ∀ hn : n ≤ M,
      |g (inject hk M (posterior hc h.limit M u G (lift hn f))) - z| < ε) :
    Tendsto (fun i => sample (fun i => reading hc (h.positive i) u (H i) (F i)) n i f) l
      (𝓝 z) := by
  obtain ⟨c,hc',_,_,R,hR⟩ := Update.Dual.result hu m u k a hk' hδ hD
  let f' (M : ℕ) := if hn : n ≤ M then lift hn f else 0
  let Y (M : ℕ) (i : I) := sample F M i (posterior hc (h.positive i) M u (H i) (f' M))
  let Z (M : ℕ) := g (inject hk M (posterior hc h.limit M u G (f' M)))
  have hn : 0 < input u k := lt_of_lt_of_le (by decide : 0 < 2)
    ((input_two u hk').trans (input_le u k))
  have ht := h.norm hn (f := fun _ => f) (g := f) fun _ => tendsto_const_nhds
  refine transfer (Y := Y) (Z := Z) hc' (ht.const_mul (B*(2^a * mass a c))) ?_ ?_
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hx ε hε,eventually_ge_atTop n] with M hM hm
    dsimp only [Z,f']
    rw [Real.dist_eq,dite_eq_left hm]
    exact hM hm
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop n,
    eventually_ge_atTop (span u*n)] with M hm hmn hms
  refine ⟨hF.vary (posterior_limit hc h hH M u (f' M)),?_⟩
  filter_upwards [hs.eventually (eventually_ge_atTop M),he,hv,hP] with i hi he' hv' hp'
  have h₁ := (hR hc (h.positive i) (hz i) he' hv' hp' hB).2 M hm hi n hms hmn f
  dsimp only [Y,f']
  rw [sample_apply _ (hmn.trans hi),sample_apply _ hi,dite_eq_left hmn]
  exact h₁.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
