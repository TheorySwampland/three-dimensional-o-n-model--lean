module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sweep.Frame

/-! Restore the omitted endpoint pieces separately. At the first
step the second endpoint is still absent, so the two frame bounds
need no independence or factorization hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sweep

open Set Metric
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Strong.Opening (frameCharge)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω : H}
    {A B D E F N P Q S T X Y : Set ℂ} {r t R d : ℝ} {p z : ℂ}

local notation "W" => planeNet G.net

structure Endpoint (Q X : Set ℂ) (p : ℂ) (r R : ℝ) : Prop where
  distance : dist p 0 = R
  large : r ≤ R
  far : Disjoint (ball p r) X
  side : Q ∩ ball p r = ball 0 R ∩ ball p r

def Rate (G : Ground H) (ε C : ℝ) : Prop :=
  ∀ (p : ℂ) (R r t : ℝ), dist p 0 = R → 0 < r → r ≤ R → 0 < t → t < ε*r →
    frameCharge G.vacuum (planeNet G.net) (ball 0 R \ closedBall p t)
      (ball p r) (ball 0 R ∩ ball p t) ≤ ENNReal.ofReal (C * (t/r)^((1:ℝ)/2))

theorem rate (h : Rim.Small G) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ Rate G ε C := by
  obtain ⟨ε,C,hε,hC,hp⟩ := h
  exact ⟨ε,C,hε,hC,fun p R r t hd hr hR ht hs =>
    hp p 0 R r t hd hr hR ht hs _ (.inl rfl)⟩

variable {q : ℂ} {ε C R' : ℝ}

theorem endpoints (m : Seamless W) (h : Vacuum G.vacuum) (g : Rate G ε C)
    (ho : IsOpen Q) (hb : Bornology.IsBounded Q) (hp : IsOpen P) (hi : P ⊆ Q)
    (hx : Disjoint Q X) (hr : 0 < r) (ht : 0 < t) (hs : t ≤ r) (he : t < ε*r)
    (h₁ : Endpoint Q X p r R) (h₂ : Endpoint Q X q r R')
    (hd : Disjoint (ball p r) (ball q t)) (hk : Q ⊆ P ∪ ball p t ∪ ball q t) :
    chargeAt G.vacuum (W P) (W Q) (W X) ≤
      ENNReal.ofReal (C * (t/r)^((1:ℝ)/2)) + ENNReal.ofReal (C * (t/r)^((1:ℝ)/2)) := by
  let Y := P ∪ (Q ∩ ball p t)
  have hy : Y ⊆ Q := union_subset hi inter_subset_left
  have hl : Q \ closedBall q t ⊆ Y := by
    intro z hz
    rcases hk hz.1 with (hz'|hz')|hz'
    · exact .inl hz'
    · exact .inr ⟨hz.1,hz'⟩
    exact (hz.2 (ball_subset_closedBall hz')).elim
  have hu : Y \ closedBall p t ⊆ P := by
    rintro z ⟨hz,hz'⟩
    exact hz.elim id fun ht => (hz' (ball_subset_closedBall ht.2)).elim
  have ha : Y ∩ ball p r = ball 0 R ∩ ball p r := by
    rw [← h₁.side]
    refine Subset.antisymm (inter_subset_inter_left _ hy) ?_
    intro z hz
    refine ⟨?_,hz.2⟩
    rcases hk hz.1 with (hz'|hz')|hz'
    · exact .inl hz'
    · exact .inr ⟨hz.1,hz'⟩
    exact (disjoint_left.mp hd hz.2 hz').elim
  refine (chargeAt_subadditive h.unit (m.planar.locality hx)
    (m.planar.isotone subset_union_left) (m.planar.isotone hy)).trans (add_le_add ?_ ?_)
  · exact (patch m h (hp.union (ho.inter isOpen_ball)) (hb.subset hy) isOpen_ball
      (hx.mono_left hi) hr ht hs h₁.far ha hu).trans
      (g _ _ _ _ h₁.distance hr h₁.large ht he)
  exact (patch m h ho hb isOpen_ball (hx.mono_left hy) hr ht hs h₂.far h₂.side hl).trans
    (g _ _ _ _ h₂.distance hr h₂.large ht he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sweep
end
