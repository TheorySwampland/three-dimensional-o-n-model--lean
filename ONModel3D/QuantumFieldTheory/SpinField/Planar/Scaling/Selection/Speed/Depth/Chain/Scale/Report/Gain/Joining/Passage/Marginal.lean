module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Excise.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Climb

/-! A moment bound survives weak tests by finite words, even as
the letter law changes. Only fixed box projections are taken before
the limit in the microscopic trial. -/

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

def Tests (l : Filter ι) (p : ι → Letters A) (q : Letters A)
    (V : ∀ i, Hilbert (p i)) (W : Hilbert q) : Prop :=
  ∀ (n : ℕ) (x : Word A n),
    Tendsto (fun i => ⟪(Hilbert.tests (p i)).word (box n) x,V i⟫)
      l (𝓝 ⟪(Hilbert.tests q).word (box n) x,W⟫)

theorem tests (hp : Words l p q) (h : Follows l p q V W) : Tests l p q V W :=
  fun n x => (follows_word (box n) x).inner hp h

theorem Tests.sub (h : Tests l p q V W) (h' : Tests l p q V' W') :
    Tests l p q (fun i => V i - V' i) (W-W') := by
  intro n x
  simp only [inner_sub_right]
  exact (h n x).sub (h' n x)

theorem Tests.moment [l.NeBot] (hp : Words l p q) (h : Tests l p q V W)
    (h₀ : ∀ i S y, 0 < entries (p i) S y) (h₁ : ∀ S y, 0 < entries q S y) (hk : 0 < k)
    (hV : ∀ᶠ i in l, NormLE (p i) k D (V i)) : NormLE q k D W := by
  obtain ⟨i,hi⟩ := hV.exists
  have hD := lpNorm_nonneg.trans hi.2
  refine limit_moment hD (full_localize h₁ W) (.of_forall fun n => ?_)
  rw [Contact.localize_expand]
  refine Balance.Moment.expand (hp := h₁) ⟨hD,?_⟩ hk
  let f (i : ι) (y : Word A n) :=
    (entries (p i) (box n) y)⁻¹ * ⟪(Hilbert.tests (p i)).word (box n) y,V i⟫
  let g (y : Word A n) := (entries q (box n) y)⁻¹ * ⟪(Hilbert.tests q).word (box n) y,W⟫
  have ht : Tendsto (fun i => (table (p i) (h₀ i) (box n)).mean (fun y => |f i y|^k))
      l (𝓝 ((table q h₁ (box n)).mean (fun y => |g y|^k))) := by
    unfold UniqueCFT.Report.Law.mean
    refine tendsto_finsetSum _ fun y _ => ?_
    have hu := hp (box n) y
    exact hu.mul ((((hu.inv₀ (h₁ _ _).ne').mul (h n y)).abs).pow k)
  apply le_of_tendsto ht
  filter_upwards [hV] with j hj
  have hh := lp_localize (h₀ j) hk (box n) hj
  rw [Contact.localize_expand] at hh
  exact (NormLE.word hh hk (h₀ j)).bound

end Passage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
