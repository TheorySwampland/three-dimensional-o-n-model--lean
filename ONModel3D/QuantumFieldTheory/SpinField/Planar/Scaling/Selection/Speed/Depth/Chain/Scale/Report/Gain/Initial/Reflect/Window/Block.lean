module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Window.Scan

/-! Assemble the measured layers at successive backward jumps into the triangular comparison. -/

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

def Tested (β : Group3 →* Equiv.Perm A) (p q : ℕ → ℤ → Letters A)
    (f g : ℕ → ℤ → ∀ r, Word A r → ℝ) (a b J : ℕ) (c C D W d : ℝ) (x : Test w L) : Prop :=
  ∀ j : ℤ, (j.natAbs:ℝ) ≤ W*(1-log x.2) →
    distance 2 a (atTime p x j) (atTime q x j) ≤ d ∧
    History (atTime p x j) (atTime q x j) D J d ∧
    Known β (atTime p x j) (atTime q x j) (atTime f x j) (atTime g x j) b c C d

theorem block (s : Request P B y u ε) (a b J : ℕ) (hc : 0 < c) (hC : 1 ≤ C)
    (hD : P.cost ≤ D) (h₀ : ∀ y a, P.κ ≤ (K.rule y).mass a) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ {r₀ k : ℕ} {z : Shape.Grid s.K s.n} (h' : Stock A s r₀ d),
      Shape.Ground z P.gain y u s.c d (Source.localSize X.t Y.t d) →
      d^(-(1/5000:ℝ)) ≤ width (extent h k) → (width (extent h k):ℝ) ≤ d^(-(1/2500:ℝ)) →
      ∀ {L W : ℝ} {x : Test w L}, Admits h'.params β hk p f X.t X.z x W →
      Admits h'.params β hk q g Y.t Y.z x W → Tested β p q f g a b J c C D W d x →
      ((k+1:ℕ):ℝ) ≤ W*(1-log x.2) → ∀ j : ℤ,
      (∀ i ≤ s.n, ((retreat j k i).natAbs:ℝ) ≤ W*(1-log x.2)) →
      Claim (atTime p x j) (atTime q x j) B y u ε d := by
  filter_upwards [Source.resolve A s X.t Y.t a b J hc hC hD] with d hd r₀ k z h' hg
    hl hw L W x hp hq ht hk' j hj
  let Z := fun i => column X Y x (retreat j k i)
  have hZ (i : ℕ) (hi : i ≤ s.n) : Evidence h'.params β X.t Y.t a b J c C D (Z i) := by
    obtain ⟨hclose,hh,hknown⟩ := ht _ (hj _ hi)
    exact ⟨pair X Y hp hq (hj _ hi),hclose,hh,
      _,_,(hp _ (hj _ hi)).1.offers,(hq _ (hj _ hi)).1.offers,hknown⟩
  have hlink (i : ℕ) (hi : i < s.n) : Nonempty (Passage h'.params (extent h k) (Z i) (Z (i+1))) := by
    have hh := pass X Y (v := h'.params) h₀ hp hq (hj (i+1) hi) hk'
    rw [retreat_next] at hh
    exact hh
  have he := hd h' hg hl hw Z hZ hlink
  unfold Z at he
  rw [retreat_zero] at he
  exact he

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
