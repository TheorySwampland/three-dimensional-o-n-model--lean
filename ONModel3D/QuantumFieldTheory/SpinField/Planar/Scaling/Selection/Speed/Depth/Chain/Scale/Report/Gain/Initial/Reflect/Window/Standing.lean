module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Window.Lane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Turn

/-! A stationary input to the thin ring estimate, with all positive trial constants uniform on the tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Window

open Filter MeasureTheory Reference Carrier Readout Stage
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (log sqrt)
open Shape (Physics Request Stock)
open Reflect.Source (Meter Known Evidence History Archive Claim)
open Meet (PositiveScale)
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {a b m h r₀ B J k n i : ℕ} {K : Channel (width h) A} {hk : Meet.Mixing.Interior K}
    {L σ C D E c η κ α y u ε U V W : ℝ} {j : ℤ} {β : Group3 →* Equiv.Perm A}
    {l : Filter ℕ} {w : ℕ → ℝ} {x : Test w L} {P : Physics} {s : Request P B y u ε}
    {p q : ℕ → ℤ → Letters A} {f g : ℕ → ℤ → ∀ r, Word A r → ℝ}
    {r : Tier.Route A (Word A h)} {z : ℕ → Letters A} {G : ℕ → ∀ j, Word A j → ℝ}

/-- The same raw potential works in the one-sided trial and in the common comparison. -/
def Trials (l : Filter ℕ) (z : ℕ → Letters A) (G : ℕ → ∀ j, Word A j → ℝ) : Prop :=
  ∃ C > (0:ℝ), ∃ J : ℕ, ∃ c > (0:ℝ), ∃ ℓ₀ : ℕ, ∀ᶠ i in l,
    ∀ ℓ m r n R : ℕ, ℓ₀ ≤ ℓ → C*(ℓ:ℝ)^4 ≤ m → r+2*m+2*ℓ ≤ n → n+m ≤ R →
      Trial (z i) (G i) (3*ℓ) m r n R (C*(1+R)^J*Real.exp (-(c*ℓ)))

/-- Input from the positive stationary construction for one fixed route. -/
structure Standing (β : Group3 →* Equiv.Perm A) (K : Channel (width h) A)
    (r : Tier.Route A (Word A h)) (κ α D : ℝ) (l : Filter ℕ) (w : ℕ → ℝ) (m : ℕ)
    (z : ℕ → Letters A) (G : ℕ → ∀ j, Word A j → ℝ) : Prop where
  state : ∀ᶠ i in l, Homogeneous (z i) ∧ Lower (z i) κ ∧ K.push (z i) = z i
  turn : ∀ᶠ i in l, Tier.Symmetric β (z i) ∧ Reflected (z i) β
  shield : ∀ᶠ i in l, Trace.Shielded r (z i) α D
  trial : Trials l z G
  gap : ∀ σ ∈ Set.Ioc (0:ℝ) 1, ∀ c > (0:ℝ), ∀ J > (0:ℝ), ∀ L : ℝ,
    ∀ᶠ x in sample l w m L, Separated (z x.1.1) (scale σ x) c J

namespace Standing

variable (H : Standing β K r κ α D l w m z G)

include H

theorem access (hk : Meet.Mixing.Interior K) (hr : r.kernel = Meet.Terminal.rule hk 0)
    (hq : Opening.Moving P.ν r η κ (β Trace.half) l w m q) :
    Opening.Access P.ν r η κ α D (β Trace.half) l w m (fun i _ => z i) q := by
  refine Opening.stationary hq ?_ H.gap
  filter_upwards [H.state,H.turn,H.shield] with i hi ht hs
  exact ⟨Trace.Fixed.of_push hk hr hi.2.2 hi.1 hi.2.1 hs,Trace.inversion_symmetric ht.1⟩

theorem lane (P : Physics) (hk : Meet.Mixing.Interior K) (hκ : 0 < κ) :
    Nonempty (Lane P β hk l w m (fun i _ => z i) (fun i _ => G i)) := by
  obtain ⟨C,hC,J,c,hc,ℓ₀,htrial⟩ := H.trial
  let t : Meter := ⟨ℓ₀,C,C,J,c,hC,hc⟩
  refine ⟨⟨t,fun i _ => Readout.stationary (z i),?_⟩⟩
  intro σ hσ B y u ε s r₀ W _ L
  have ht : Tendsto (fun x : Test w L => x.1.1) (sample l w m L) l :=
    tendsto_comap.comp (first l w m L)
  have hs := H.gap σ hσ s.c s.narrow.1 _ (Shape.extra_pos s.K B) L
  filter_upwards [ht.eventually H.state,ht.eventually H.turn,ht.eventually htrial,hs]
    with x hz hturn htest hgap h' j _
  refine ⟨⟨.fixed hz.1 hturn.2 hgap,hz.1,Meet.Reading.positive hz.2.1 hκ,hturn.1,htest⟩,?_⟩
  exact fun k _ => .fixed (Carries.stationary hk hz.2.2 k) hgap

end Standing

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
