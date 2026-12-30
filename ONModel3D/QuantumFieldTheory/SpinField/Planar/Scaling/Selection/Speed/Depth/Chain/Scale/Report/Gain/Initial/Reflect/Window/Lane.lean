module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Source.Claim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Source.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Opening.Window

/-! Individual trials and the common terminal rule on a logarithmic window of either type of chain. -/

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

def atTime {X : Type} (p : ℕ → ℤ → X) (x : Test w L) (j : ℤ) : X :=
  p x.1.1 (x.1.2.val+j)

def scale (σ : ℝ) (x : Test w L) : ℝ := (sqrt x.2)^σ

/-- Information for one side at one translate. -/
structure Features (v : Parameters) (β : Group3 →* Equiv.Perm A) (t : Meter)
    (p : Letters A) (f : ∀ r, Word A r → ℝ) (z : Price A) : Prop where
  side : Readout.Side v β p z
  hom : Homogeneous p
  pos : ∀ V y, 0 < entries p V y
  sym : Tier.Symmetric β p
  offers : t.offers p f

def Admits (v : Parameters) (β : Group3 →* Equiv.Perm A) (hk : Meet.Mixing.Interior K)
    (p : ℕ → ℤ → Letters A) (f : ℕ → ℤ → ∀ r, Word A r → ℝ) (t : Meter)
    (z : ℕ → ℤ → Price A) (x : Test w L) (C : ℝ) : Prop :=
  ∀ j : ℤ, (j.natAbs:ℝ) ≤ C*(1-log x.2) →
    Features v β t (atTime p x j) (atTime f x j) (atTime z x j) ∧
    ∀ k : ℕ, ((k+1:ℕ):ℝ) ≤ C*(1-log x.2) →
      Readout.Link v (Recovery.Layer.Band.Tree.power (Meet.Terminal.rule hk) k) (atTime p x j) (atTime p x (j+(k+1:ℕ)))
        (atTime z x j) (atTime z x (j+(k+1:ℕ)))

/-- The pointwise source and its price are fixed before all the comparison parameters. -/
structure Lane (P : Physics) (β : Group3 →* Equiv.Perm A) (hk : Meet.Mixing.Interior K)
    (l : Filter ℕ) (w : ℕ → ℝ) (m : ℕ) (p : ℕ → ℤ → Letters A)
    (f : ℕ → ℤ → ∀ r, Word A r → ℝ) where
  t : Meter
  z : ℕ → ℤ → Price A
  live : ∀ σ ∈ Set.Ioc (0:ℝ) 1, ∀ {B : ℕ} {y u ε : ℝ} (s : Request P B y u ε)
    (r₀ : ℕ), ∀ C > (0:ℝ), ∀ L : ℝ, ∀ᶠ x in sample l w m L,
    ∀ h : Stock A s r₀ (scale σ x), Admits h.params β hk p f t z x C

variable (X : Lane P β hk l w m p f) (Y : Lane P β hk l w m q g)

def column (x : Test w L) (j : ℤ) : Layer A :=
  ⟨atTime p x j,atTime q x j,atTime X.z x j,atTime Y.z x j⟩

theorem pair {v : Parameters} (h₁ : Admits v β hk p f X.t X.z x C)
    (h₂ : Admits v β hk q g Y.t Y.z x C) (hj : (j.natAbs:ℝ) ≤ C*(1-log x.2)) :
    Input v β (column X Y x j) := by
  have hl := (h₁ _ hj).1
  have hr := (h₂ _ hj).1
  exact ⟨hl.side,hr.side,hl.hom,hr.hom,hl.pos,hr.pos,hl.sym,hr.sym⟩

theorem pass {v : Parameters} (h₀ : ∀ y a, v.κ ≤ (K.rule y).mass a)
    (h₁ : Admits v β hk p f X.t X.z x C) (h₂ : Admits v β hk q g Y.t Y.z x C)
    (hj : (j.natAbs:ℝ) ≤ C*(1-log x.2)) (hw : ((k+1:ℕ):ℝ) ≤ C*(1-log x.2)) :
    Nonempty (Passage v (extent h k) (column X Y x (j+(k+1:ℕ))) (column X Y x j)) :=
  ⟨⟨_,power_floor hk h₀ k,(h₁ _ hj).2 _ hw,(h₂ _ hj).2 _ hw⟩⟩

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
