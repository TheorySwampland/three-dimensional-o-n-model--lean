module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Adjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint

/-! Pass block sums through a varying corrected channel. Enlarging
all cells to the same cube gives a fixed finite matrix for each box. -/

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

/-- Corrections may change the active cell. The whole block is the
common input for the transition matrices. -/
def Approaches (l : Filter ι) (hs : ∀ i, Meet.Mixing.Interior (L i)) (hc : Meet.Mixing.Interior K) : Prop :=
  ∀ (x : Word A m) (a : A), Tendsto (fun i => (Meet.Terminal.rule (hs i) 0 x).mass a)
    l (𝓝 ((Meet.Terminal.rule hc 0 x).mass a))

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Approaches.matrix {hs : ∀ i, Meet.Mixing.Interior (L i)} {hc : Meet.Mixing.Interior K} (h : Approaches l hs hc)
    {n : ℕ} (x : Word A (combine n m)) (y : Word A n) :
    Tendsto (fun i => (transition (N := n) (Meet.Terminal.rule (hs i)) x).mass y)
      l (𝓝 ((transition (N := n) (Meet.Terminal.rule hc) x).mass y)) :=
  tendsto_finsetProd univ fun j _ => h (group A n m x j) (y j)

variable [Nonempty A]

theorem whole_column {q' : Letters A} (hc : Meet.Mixing.Interior K) (hh : Homogeneous q)
    (h₁ : ∀ S x, 0 < entries q S x) (he : K.push q = q') (F : Hilbert q)
    {n : ℕ} (x : Word A n) :
    ⟪(Hilbert.tests q').word (box n) x,Carrier.advance hh h₁ he F⟫ =
      ∑ y : Word A (combine n m),
        ⟪(Hilbert.tests q).word (box (combine n m)) y,blockSum hh m F⟫ *
          (transition (N := n) (Meet.Terminal.rule hc) y).mass x := by
  refine (L2.inner_indicatorConstLp_one (measurable_event (box n) x) (measure_ne_top _ _) _).trans ?_
  rw [Carrier.advance_apply,Spatial.column h₁ he (Meet.Terminal.support hc n)]
  refine sum_congr rfl fun y _ => ?_
  rw [show ⟪(Hilbert.tests q).word (box (combine n m)) y,blockSum hh m F⟫ = _ from
    L2.inner_indicatorConstLp_one (measurable_event _ y) (measure_ne_top _ _) (blockSum hh m F)]
  rfl

theorem transfer_step {hs : ∀ i, Meet.Mixing.Interior (L i)} {hc : Meet.Mixing.Interior K}
    (h : Approaches l hs hc) (hp : Words l p q) (hv : Follows l p q V W)
    (hh : ∀ i, Homogeneous (p i)) (hq : Homogeneous q)
    (h₀ : ∀ i S y, 0 < entries (p i) S y) (h₁ : ∀ S y, 0 < entries q S y)
    (he : ∀ i, (L i).push (p i) = p' i) (hf : K.push q = q) :
    Tests l p' q (fun i => Carrier.advance (hh i) (h₀ i) (he i) (V i)) (Carrier.advance hq h₁ hf W) := by
  have hb : Follows l p q (fun i => blockSum (hh i) m (V i)) (blockSum hq m W) := by
    simp only [blockSum_apply]
    exact Follows.sum _ fun x _ => hv.translate hh hq x.val
  intro n x
  rw [whole_column hc]
  simp_rw [fun i => whole_column (hs i) (hh i) (h₀ i) (he i) (V i) x]
  exact tendsto_finsetSum _ fun y _ => (tests hp hb (combine n m) y).mul (h.matrix y x)

end Passage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
