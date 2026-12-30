module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Window.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Shape.Supply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the total sample width after all geometric constants and before the moving centres. -/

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
    {r : Tier.Route A (Word A h)} {e : A ≃ A}

variable (X : Lane P β hk l w m p f) (Y : Lane P β hk l w m q g)

def Sums (β : Group3 →* Equiv.Perm A) (l : Filter ℕ) (w : ℕ → ℝ) (m : ℕ)
    (p q : ℕ → ℤ → Letters A) (f g : ℕ → ℤ → ∀ r, Word A r → ℝ)
    (a b : ℕ) (c σ : ℝ) : Prop :=
  ∀ W > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ L : ℝ, ∀ᶠ x in sample l w m L, near p q a C x →
    ∀ j : ℤ, (j.natAbs:ℝ) ≤ W*(1-log x.2) →
      Known β (atTime p x j) (atTime q x j) (atTime f x j) (atTime g x j) b c C (scale σ x)

theorem combine (s : Request P B y u ε) (hw : PositiveScale l w) (hσ : σ ∈ Set.Ioc (0:ℝ) 1)
    (hc : 0 < c) (hh : 1 ≤ h) (h₀ : ∀ y a, P.κ ≤ (K.rule y).mass a)
    (hA : Archive P.ν r η κ α D) (hX : Opening.Access P.ν r η κ α D e l w m p q)
    (hs : Sums β l w m p q f g a b c σ)
    (hg : ∀ᶠ d in 𝓝[>] (0:ℝ),
      ∃ z : Shape.Grid s.K s.n, Shape.Ground z P.gain y u s.c d (Source.localSize X.t Y.t d)) (U : ℝ) :
    ∃ C > (0:ℝ), ∀ L : ℝ, ∀ᶠ x in sample l w m L, near p q a C x →
      ∀ j : ℤ, (j.natAbs:ℝ) ≤ U*(1-log x.2) →
        Claim (atTime p x j) (atTime q x j) B y u ε (scale σ x) := by
  obtain ⟨V,hV,hjump⟩ := Shape.jump h hh
  obtain ⟨T,hT,E,hE,J,hscan⟩ := scan hw hσ a hA hX
  let W := max T (max V (U+s.n*V))
  have hT' : T ≤ W := le_max_left _ _
  have hV' : V ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have hU' : U+s.n*V ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  have hW := hT.trans_le hT'
  obtain ⟨C,hC,hknown⟩ := hs W hW
  obtain ⟨r₀,hr⟩ := Shape.supply A s
  have hb := block X Y s a b J hc hC hE h₀
  refine ⟨max C (W+W),(zero_lt_one.trans_le hC).trans_le (le_max_left _ _),fun L => ?_⟩
  have ht := Opening.small hw hσ.1 m L
  have hx := Gain.radius hw m L
  filter_upwards [hx.pos,hx.zero.eventually_le_const one_pos,ht.eventually hjump,ht.eventually hr,
    ht.eventually hb,ht.eventually hg,hscan W hT' L,hknown L,
    X.live σ hσ s r₀ W hW L,Y.live σ hσ s r₀ W hW L] with x hx hx' hjump hr hb hg
      hscan hknown hp hq hn j hj
  obtain ⟨k,hk',h₁,h₂⟩ := hjump
  obtain ⟨z,hz⟩ := hg
  have hℓ := zero_le_one.trans (Trace.log_large hx hx')
  have hk₀ := scaled (x := x) hx hx' hσ (zero_le_one.trans hV) le_rfl hk'
  have hk₁ := hk₀.trans (mul_le_mul_of_nonneg_right hV' hℓ)
  have he (i : ℕ) (hi : i ≤ s.n) : ((retreat j k i).natAbs:ℝ) ≤ W*(1-log x.2) :=
    (retreat_le hi hj hk₀).trans (mul_le_mul_of_nonneg_right hU' hℓ)
  have hs₁ := hscan (shrink hℓ (le_max_right _ _) hn)
  have hs₂ := hknown (shrink hℓ (le_max_left _ _) hn)
  refine hb hr hz h₁ h₂ (hp hr) (hq hr) ?_ hk₁ j he
  intro i hi
  exact ⟨(hs₁ _ hi).1,(hs₁ _ hi).2,hs₂ _ hi⟩

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
