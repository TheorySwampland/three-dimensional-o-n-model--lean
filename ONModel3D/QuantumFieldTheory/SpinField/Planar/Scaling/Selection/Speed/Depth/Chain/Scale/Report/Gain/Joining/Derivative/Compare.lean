module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Log
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Tail

/-! Only the clipped column and the finite logarithm are moved. All estimates on the discarded part use the incoming law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative

open Finset Filter MeasureTheory Reference Carrier
open Meet.Reading (Hilbert project positive)
open Meet.Restart
open Meet.Restart.Layer (translate difference difference_bound)
open Meet.Taylor (table loss loss_nonneg)
open Recovery.Letter (Word)
open Real (exp log)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {κ d D c C B ε : ℝ} {n R k : ℕ}

open Joining.Transport (Near)
open Tier (lo)
open Carrier.Balance (NormLE)

def cost (κ c C d T D B Y ε : ℝ) (n R : ℕ) :=
  price κ c C R + (2*((1+(Real.sqrt κ)⁻¹)*
    (price κ c C R + (T*D*exp (-(d/4*n)) + 2*((box n).card*B))) +
    2*(loss κ (box R)+(box n).card*Y)*ε) + 2*(loss κ (box R)*ε))

theorem transfer (hd : 0 < d) :
    ∃ T > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Nonempty A] {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
      {κ c C D B Y ε : ℝ} {n R k : ℕ} {V : Hilbert p} {X : Hilbert q} {f : Word A n → ℝ}
      (hh : Homogeneous p) (hh' : Homogeneous q), 0 < κ → Lower p κ → Lower q κ →
      0 ≤ C → Passage.Annular p c C → Passage.Annular q c C →
      2 ≤ k → 0 < D → Tier.Slim hp (2*k) d D V →
      Identifies p (Carrier.gradient hh (canon hp V) 0) → Identifies q X →
      2*n ≤ R → 4 ≤ R → 0 ≤ ε → Near (table p hp (box R)) (table q hq (box R)) (ε^2) →
      0 ≤ Y → (∀ x, |f x| ≤ Y) → NormLE p k B (V - (Hilbert.tests p).expand (box n) f) →
      ‖Carrier.gradient hh' (canon hq ((Hilbert.tests q).expand (box n) f)) 0 - X‖ ≤
        cost κ c C d T D B Y ε n R := by
  obtain ⟨T,hT,ht⟩ := incoming hd
  refine ⟨T,hT,?_⟩
  intro A _ _ _ _ p q hp hq κ c C D B Y ε n R k V X f hh hh' hκ hl hl' hC ha ha'
    hk hD hs hp' hq' hr hR hε hnear hY hf hv
  have he := ht hp hh hk hD hs
    ((Hilbert.sample p hp).localize_expand (le_refl (box n)) f) hv
  have h₁ := hp'.price_bound hκ hl ha hC hR
  have h₂ := hq'.price_bound hκ hl' ha' hC hR
  have h₃ := change_whole hκ hl hl' hnear hε
    (mul_nonneg (Nat.cast_nonneg _) hY) (block_bound hr hf)
  rw [block_expand hh',block_expand hh,map_sub,map_sub] at h₃
  rw [local_gradient hq hh' ((Hilbert.sample q hq).localize_expand (le_refl (box n)) f),
    norm_sub_rev]
  rw [norm_sub_rev] at h₁
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₂ (h₃.trans ?_))
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add h₁ he)) (by positivity)) le_rfl) zero_le_two) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative
end
