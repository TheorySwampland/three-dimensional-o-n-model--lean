module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Advance

/-! Passage across a changing posterior uses the finite-column
formula and the uniform layer budget at the destination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Filter Finset MeasureTheory Reference Contact
open Feedback (summed)
open Selection.Meet Selection.Meet.Reading
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ι : Type*} {l : Filter ι} {p : ι → Letters A} {q : Letters A}
    {V : ∀ i, Hilbert (p i)} {W : Hilbert q} {k : ℕ} {d D : ℝ}

variable [Nonempty A] {m : ℕ} {K : Channel (width m) A}

theorem advance_word {q' : Letters A} (hh : Homogeneous q)
    (h₁ : ∀ S x, 0 < entries q S x) (he : K.push q = q') (F : Hilbert q)
    (S : Finset Site) (x : ↥S → A) :
    ⟪(Hilbert.tests q').word S x,Carrier.advance hh h₁ he F⟫ =
      ∑ y : ↥(K.support S) → A,
        ⟪(Hilbert.tests q).word (K.support S) y,blockSum hh m F⟫ * (K.block S y).mass x := by
  refine (L2.inner_indicatorConstLp_one (measurable_event S x) (measure_ne_top _ _) _).trans ?_
  rw [Carrier.advance_apply,Spatial.column h₁ he (show K.support S ⊆ K.support S from le_rfl)]
  refine sum_congr rfl fun y _ => ?_
  rw [show ⟪(Hilbert.tests q).word (K.support S) y,blockSum hh m F⟫ = _ from
    L2.inner_indicatorConstLp_one (measurable_event _ y) (measure_ne_top _ _) (blockSum hh m F)]
  rfl

variable {p' : ι → Letters A} {V' : ∀ i, Hilbert (p' i)}

theorem follows_step [l.NeBot] (hp : Words l p q) (hp' : Words l p' q)
    (h₀ : ∀ i S x, 0 < entries (p i) S x) (h₀' : ∀ i S x, 0 < entries (p' i) S x)
    (h₁ : ∀ S x, 0 < entries q S x) (hh : ∀ i, Homogeneous (p i)) (hq : Homogeneous q)
    (hK : K.push q = q) (hk : 1 ≤ k) (hd : 0 < d)
    (hf : ∀ᶠ i in l, Decays (p' i) (2*k) d D (canon (h₀' i) (V' i)))
    (he : ∀ᶠ i in l, ∃ hj : K.push (p i) = p' i, V' i = Carrier.advance (hh i) (h₀ i) hj (V i))
    (hc : Follows l p q V W) :
    Follows l p' q V' (Carrier.advance hq h₁ hK W) := by
  have hbs : Follows l p q (fun i => blockSum (hh i) m (V i)) (blockSum hq m W) := by
    simp only [blockSum_apply]
    exact Follows.sum _ fun x _ => hc.translate hh hq x.val
  refine follows_of_box hp' h₀' h₁ hk hd hf fun n x => ?_
  rw [advance_word]
  have ht (y : ↥(K.support (box n)) → A) :=
    ((follows_word _ y).inner hp hbs).mul_const ((K.block (box n) y).mass x)
  refine (tendsto_finsetSum univ (fun y _ => ht y)).congr' ?_
  filter_upwards [he] with i hi
  obtain ⟨hj,hi⟩ := hi
  rw [hi,advance_word]

theorem stationary_step (hh : Homogeneous q) (h₁ : ∀ S x, 0 < entries q S x)
    {hK : K.push q = q} (e : Orbit.Estimates hK) (X : LocalTest.regular hK) :
    Carrier.advance hh h₁ hK X.val = (Restart.Layer.advance hh e X).val := by
  rw [Carrier.advance_apply,blockSum_apply,Restart.Layer.advance_apply,← sum_attach (box m),attach_eq_univ,map_sum]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
