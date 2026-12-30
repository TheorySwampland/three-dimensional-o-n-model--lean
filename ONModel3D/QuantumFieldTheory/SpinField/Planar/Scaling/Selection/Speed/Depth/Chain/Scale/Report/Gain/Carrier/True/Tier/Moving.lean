module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Consecutive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Source
import Mathlib.Tactic.Positivity

/-! One route and one floor work along every physical chain with this
rule. At a late accepted step with the mixed estimate the fixed layers obey
the block posterior identity with a common exponential budget. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Critical Filter MeasureTheory NonGaussian Reference Stress
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Layer.Band.Tree (grouped one)
open Meet.Restart
open UniqueCFT.Report (Law)
open Feedback (summed)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}

/-- A common chain of positive channels between the word and the next letter. -/
theorem masked_route {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {A J Z : Type} [Fintype A] [Nonempty A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype Z] [Nonempty Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {q₀ r m : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
    {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain} {ε d δ τ freq z t η : ℝ}
    {g : J → RealTest} {h : Tag.Fits ν ε f R e d} {hψ : Recovery.Layer.Match.Stair.Interior ψ}
    (u : Rule hν hS h hψ freq δ τ g m z t) (hm : 0 < m) (hη : 0 < η) (hε : ε ≤ η) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    let hK : Meet.Mixing.Interior K := Tagged.Omit.interior
    let q := letters hν S h ψ freq g m z t
    let P := fun L => masked hν hS h hψ (accepted ν g m z t L) freq g m z t L
    ∀ H : Word (A × Tag.Bits) m → Law Z, ∀ w : Trail Z,
    ∃ r : Route (A × Tag.Bits) (Word (A × Tag.Bits) m), r.kernel = Meet.Terminal.rule hK 0 ∧
      ∃ κ > (0:ℝ), κ ≤ 1 ∧ ∀ L, ∀ᶠ i in atTop, Reported ν (q L i) (P L i) κ η ∧
        (accepted ν g m z t L i → w.Start (grouped (P L i) m) (Meet.Terminal.rule hK 0) H (η/2) →
          r.Valid (grouped (P L i) m) η ∧
          Flight ν (q L (i+1)) (P L (i+1)) κ η r.length (grouped (P L i) m) (rule hK)) := by
  intro K hK q P H w
  obtain ⟨r',he,a,ha,hf⟩ := selected_route hK w H hη
  obtain ⟨b,hb,hb',hfloor⟩ := masked_floor hν hS h hψ freq g m z t
  let κ := min b (min a (b^(box m).card))
  have hκ : 0 < κ := lt_min hb (lt_min ha (by positivity))
  have hκ' : κ ≤ b := min_le_left _ _
  have hκa : κ ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hκb : κ ≤ b^(box m).card := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r',he,κ,hκ,hκ'.trans hb',fun L => ?_⟩
  obtain ⟨_,_,_,hrep⟩ := reported u hm L
  have hr : ∀ᶠ i in atTop, Reported ν (q L i) (P L i) b ε :=
    hrep.mono fun i hi => ⟨hi.draw,hi.small,hi.repeated,hb,hb',hfloor _ _ _⟩
  filter_upwards [hr,(tendsto_add_atTop_nat 1).eventually hr] with i hi hi'
  refine ⟨reported_mono hi hκ hκ' hε,fun hacc hx => ?_⟩
  have ho : P L (i+1) = (one (P L i) m (Meet.Terminal.rule hK)).output := ite_eq_left hacc
  exact hf hκa hκb hi (reported_mono hi' hκ hκ' hε) ho hx

/-- The budget is uniform across all late accepted steps with the mixed estimate. -/
theorem moving (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (hs : Pinned.Sealed ν) :
    ∃ η₀ > (0:ℝ), ∀ {A J Z : Type} [Fintype A] [Nonempty A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype Z] [Nonempty Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {q₀ r m : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
    {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain} {ε d δ τ freq z t η : ℝ}
    {g : J → RealTest} {h : Tag.Fits ν ε f R e d} {hψ : Recovery.Layer.Match.Stair.Interior ψ}
    (_ : Rule hν hS h hψ freq δ τ g m z t), 0 < m → 0 < η → ε ≤ η → η ≤ η₀ →
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    let hK : Meet.Mixing.Interior K := Tagged.Omit.interior
    let q := letters hν S h ψ freq g m z t
    let P := fun L => masked hν hS h hψ (accepted ν g m z t L) freq g m z t L
    ∀ H : Word (A × Tag.Bits) m → Law Z, ∀ w : Trail Z,
    ∀ L k : ℕ, 0 < k → ∃ d₀ > (0:ℝ), ∃ D₀ > (0:ℝ),
      let hh := homogeneous hν hS h hψ freq g m z t L
      let F := fun i => fixed ν (q L i) (P L i)
      ∀ᶠ i in atTop, accepted ν g m z t L i →
        w.Start (grouped (P L i) m) (Meet.Terminal.rule hK 0) H (η/2) →
        ∀ (hq : ∀ V x, 0 < entries (q L i) V x) (hq' : ∀ V x, 0 < entries (q L (i+1)) V x)
          (hk : K.push (q L i) = q L (i+1)),
        ∃ W : Meet.Reading.Hilbert (q L (i+1)), Decays (q L (i+1)) (2*k) d₀ D₀ (canon hq' W) ∧
          Couple.Shifts (hh (i+1)) (2*k) d₀ D₀
            (summed (q L (i+1)) (F (i+1)) - (advance (hh i) hq hk (summed (q L i) (F i)) + W)) := by
  obtain ⟨η₀,hη₀,hstep⟩ := gen_step hν
  refine ⟨η₀,hη₀,?_⟩
  intro A J Z _ _ _ _ _ _ _ _ _ q₀ r m ψ f R e ε d δ τ freq z t η g h hψ u hm hη hε hη' K hK q P H w L k hk
  obtain ⟨r',_,κ,hκ,hκ',hr⟩ := masked_route u hm hη hε H w
  obtain ⟨B,hB,ht⟩ := readings hν hS hp hw hs hm L
  obtain ⟨d₀,hd₀,D₀,hD₀,hstep⟩ := hstep κ hκ hκ' k hk m r'.length B hB
  refine ⟨d₀,hd₀,D₀,hD₀,?_⟩
  intro hh F
  filter_upwards [hr L,(tendsto_add_atTop_nat 1).eventually (hr L),
    (radius_top hm L).eventually (eventually_ge_atTop 1)] with i hi hi' hL hacc hx hq hq' hk'
  have h₁ : F i = layers hi.1 := fixed_eq hi.1
  have h₂ : F (i+1) = layers hi'.1 := fixed_eq hi'.1
  rw [h₁,h₂]
  exact hstep hi'.1 hi.1 (hh (i+1)) (hh i) hK hk' (hi.2 hacc hx).2 hη' hL (ht i) (ht (i+1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
