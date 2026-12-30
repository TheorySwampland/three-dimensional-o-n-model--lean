module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Recurrent

/-! The true one-step posterior equation at positive stationary
letters follows by testing finite source updates on fixed boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter Finset MeasureTheory Reference Carrier
open Carrier.Contact (Follows Words follows_word follows_expand)
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Recovery.Letter (Word)
open Balance (NormLE)
open scoped Classical Topology RealInnerProductSpace

namespace Passage

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ι : Type*} {l : Filter ι} {p : ι → Letters A} {q : Letters A}
    {V V' : ∀ i, Hilbert (p i)} {W W' : Hilbert q} {k : ℕ} {D : ℝ}

open Meet.Reading (measurable_event)
open Recovery.Layer.Band.Tree (combine transition group)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {m : ℕ} {K : Channel (width m) A} {L : ι → Channel (width m) A}
    {p' : ι → Letters A}

variable [Nonempty A] {U : ∀ i, Hilbert (p' i)}
    {μ : Balance.Schedule} {r : Tier.Route A (Word A m)} {d : ℝ}

def centered (q : Letters A) (n : ℕ) (G : Word A n → ℝ) : Hilbert q :=
  (Hilbert.tests q).expand (box n) fun y => G y + -(∑ z, entries q (box n) z * G z)

omit [Nonempty A] in
theorem centered_limit (hp : Words l p q) {n : ℕ}
    {F : ι → Word A n → ℝ} {G : Word A n → ℝ}
    (ht : ∀ y, Tendsto (fun i => F i y) l (𝓝 (G y))) :
    Follows l p q (fun i => centered (p i) n (F i)) (centered q n G) :=
  follows_expand fun y => (ht y).add (tendsto_finsetSum _ fun z _ =>
    (hp (box n) z).mul (ht z)).neg

/-- The source at a finite stage is centered for its own output
law. The constants need not be chosen consistently across box sizes. -/
theorem recurrent [l.NeBot] {hs : ∀ i, Meet.Mixing.Interior (L i)} {hc : Meet.Mixing.Interior K}
    (h : Approaches l hs hc) (hp : Words l p q) (hp' : Words l p' q)
    (hv : Follows l p q V W) (hu : Follows l p' q U W)
    (hh : ∀ i, Homogeneous (p i)) (hq : Homogeneous q)
    (h₀ : ∀ i S y, 0 < entries (p i) S y) (h₀' : ∀ i S y, 0 < entries (p' i) S y)
    (h₁ : ∀ S y, 0 < entries q S y) (he : ∀ i, (L i).push (p i) = p' i)
    (hf : K.push q = q) (hk : 0 < k)
    (ha : ∀ n : ℕ, 16 ≤ n → ∃ G : ι → Word A n → ℝ,
      (∀ y, Tendsto (fun i => G i y) l (𝓝 (Balance.source μ r q q h₁ h₁ n y))) ∧
      ∀ᶠ i in l, NormLE (p' i) k (D*Real.exp (-(d*n)))
        (U i - Carrier.advance (hh i) (h₀ i) (he i) (V i) - centered (p' i) n (G i))) :
    Recurrent μ r hq h₁ hf k d D W := by
  intro n hn
  obtain ⟨G,hG,hM⟩ := ha n hn
  have ht := transfer_step h hp hv hh hq h₀ h₁ he hf
  have hz := ((tests hp' hu).sub ht).sub (tests hp' (centered_limit hp' hG))
  exact ⟨_,hz.moment hp' h₀' h₁ hk hM⟩

end Passage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
