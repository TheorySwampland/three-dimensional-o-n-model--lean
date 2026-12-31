module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Posterior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A single posterior coefficient maps moving rows to moving rows.
Convergence can be tested against any controlled fixed functional. -/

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
open Actual.Update.Dual (Priced reading)
open Actual.Update.Ring (Physical Step input)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Letter.Packet (Controlled)
open Letter.Period.Local.Control (Bound)
open Meet.Restart.Layer (average)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ D B : ℝ}
    {p' : I → Letters A} {H : I → Layers A} {G : Layers A}

def Approximates (hc : Meet.Mixing.Interior K) (hk : K.push q = q) (u : ℕ)
    (G : Layers A) (T : Module.End ℝ (regular hk)) : Prop :=
  ∀ (n : ℕ) (f : Test A n) (a p : ℕ), 2 ≤ p → ∀ ε > (0:ℝ),
    ∀ᶠ M : ℕ in atTop, ∀ hn : n ≤ M, Moment.size hk a p
      (inject hk M (posterior hc (Meet.Reading.Reverse.positive hk) M u G (lift hn f)) -
        T (inject hk n f)).val < ε

theorem read (h : Base l p q) (hc : Meet.Mixing.Interior K) (hs : Tendsto s l atTop)
    (hu : Physical ν η) (hz : ∀ i S x, 0 < entries (p' i) S x)
    (he : ∀ᶠ i in l, Step ν hc (p i) (p' i) η)
    (u : ℕ) (hδ : 0 < δ) (hD : 0 < D) (hH : LayersLimit l H G)
    (hv : ∀ᶠ i in l, Decays (p i) (input u k) δ D (H i))
    (hF : Realizes l F g) (hk' : 0 < k) (hB : 0 ≤ B)
    (hP : ∀ᶠ i in l, Update.Dual.Priced (p' i) k a B (F i)) (hg : Controlled g)
    {T : Module.End ℝ (regular hk)} (ht : Approximates hc hk u G T) :
    Realizes l (fun i => reading hc (h.positive i) u (H i) (F i)) (g.comp T) := by
  intro n f
  rw [LinearMap.comp_apply]
  refine pass h hc hs hu hz he u hδ hD hH hv hF hk' hB hP f ?_
  intro ε hε
  obtain ⟨r,t,ht',b,hb,hm⟩ := hg
  have hb' : 0 < b+1 := by positivity
  filter_upwards [ht n f r t ht' (ε/(b+1)) (by positivity)] with M hM hn
  rw [← Real.norm_eq_abs,← map_sub]
  refine (hm _).trans_lt ?_
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Moment.size_nonneg ..)) ((lt_div_iff₀' hb').mp (hM hn))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
