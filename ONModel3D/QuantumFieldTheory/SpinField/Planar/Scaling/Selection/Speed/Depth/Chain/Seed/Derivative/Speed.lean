module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Speed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Stationary
import Mathlib.Tactic.Ring

/-! The entire physical entrance interval eventually lies in the
regular probe region. A bound on the explicit signed response
therefore controls the adjacent detector displacement. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m L : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t Δ : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}


open Asymptotics Reference
open Thermal.Exclusion.Wall.Prediction (pin)
open Meet.Weight (actual)
variable [MeasurableSingletonClass A] {l : Filter ℕ} {w D : ℕ → ℝ}
    {p : RealTest} {c : Spacing}
    (u : Rule hν hS h hψ freq δ τ g m z t)
    (hδ : 0 < δ) (hτ : τ ≤ δ/2)
    (hw : Meet.PositiveScale l w) (hc : Common l w D)
    (ha : ∀ᶠ n in l, accepted ν g m z t L n)
    (hs : Tendsto (ratio hν S p c ∘ radius m L) l (𝓝 1))

include hw hc in
theorem late {F : ℝ → Prop} (hl : l ≤ atTop) (s₀ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hf : ∀ᶠ s in atTop, F s) :
    ∀ᶠ n in l, ∀ s ≥ time s₀ ℓ n, F (s - ℓ * actual w D n) := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp hf
  have ht := (((tendsto_time s₀ hℓ).mono_left hl).comp (lag hw hc 0)).eventually_ge_atTop a
  filter_upwards [ht,segment hw hc (Eventually.of_forall fun _ => trivial) 0] with n hn hk s hs
  have he : time s₀ ℓ (n+0-actual w D n) = time s₀ ℓ n - ℓ * actual w D n := by
    rw [Nat.add_zero,time,time,Nat.cast_sub hk.1]
    ring
  apply ha
  exact hn.trans (he.trans_le (sub_le_sub hs le_rfl))

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

include u hδ hτ hw hc ha hs in
theorem response_speed (hl : l ≤ atTop) (hp : p ≠ 0) (hm : 0 < m)
    (T : Detector (A × Tag.Bits) X)
    (hd : let K := Tagged.Omit.channel ψ f R e freq g m z t
      let Q := response ν S p c (Tag.tests ψ f) (Tag.channel e R freq)
      let ℓ := Real.log (width m)
      let t₀ := Speed.time (Real.log (width L)) ℓ
      ∃ C ≥ (0:ℝ), ∀ᶠ n in l, ∀ x ∈ Set.Icc (t₀ n) (t₀ (n+1)),
        let k := actual w D n
        ‖T.eval (K.advance^[k] (Q (x-ℓ*k)))‖ ≤ C*w n) :
    let Z := letters hν S h ψ freq g m z t L
    (fun n => T.read (Z (n+1)) - T.read (Z n)) =O[l] w := by
  apply speed u hδ hτ hw hc ha hs hm T
  obtain ⟨C,hC,hbound⟩ := hd
  refine ⟨C,hC,?_⟩
  have hlate := late hw hc hl (Real.log (width L)) (log_width hm)
    (Observation.eventually_pos hν hS hp)
  filter_upwards [hlate,hbound] with n hn hb x hx
  exact ⟨_,curve_derivative hS c (Tag.tests ψ f) (Tag.channel e R freq)
    (Tag.channel_continuous e R freq h.continuous)
    (Tag.channel_analytic e R freq h.analytic)
    (Tagged.Omit.channel ψ f R e freq g m z t) (actual w D n) T (hn _ hx.1),hb x hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
