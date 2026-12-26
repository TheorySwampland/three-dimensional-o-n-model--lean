module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Algebra

/-! At the lower endpoint the transfer beyond the three allocations
has coefficient zero. At the upper endpoint it carries a charge above
the cap. The two remaining terms give the desired two-coordinate step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open Filter
open Cloud (Stage cluster)
open Collision.Lower (mean spread)
open Collision.Ring (Stack)
open Replica.Free (Legs)

variable {ν : State} {z : UnitFn} {X : LatticeFamily} {μ : FieldLaw 2} {b : ℕ → ℝ}
  {Δ c t ε α γ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack} {e : Bool} {k : ℕ}

private theorem excess (hs : Fits Q A S) (h : Input ν X z μ Δ) (hb : CollisionLaw μ Δ b)
    (hc : Room A S c) (e : Bool) (d i j : ℕ) (hz : γ = 0 ∨ b i = 0 ∨ b j = 0)
    (t : ℝ) (hε : 0 < ε) :
    ∀ᶠ a in (cluster : Filter Stage), ∀ {P N : Legs}, Fresh A e c a.2 P N →
      P.length + N.length ≤ d → |t * (γ * read ν z S e a P N i j)| ≤ ε := by
  rcases hz with rfl | hz
  · exact Eventually.of_forall fun _ _ _ => by simp [hε.le]
  have ht : 0 < |t*γ|+1 := by positivity
  filter_upwards [hs.capped h hb hc e d i j hz (div_pos hε ht)] with a ha P N hf hn
  rw [← mul_assoc,abs_mul]
  have hx := (le_div_iff₀ ht).mp (ha hf hn)
  linarith only [hx,abs_nonneg (read ν z S e a P N i j)]

private theorem discard {x y u v C : ℝ} (h₁ : |x - (y + t * (u+v))| ≤ C + ε/2)
    (h₂ : |t*v| ≤ ε/2) : |x - (y + t*u)| ≤ C + ε := by
  rw [abs_le] at *
  constructor <;> linarith only [h₁,h₂]

theorem advance_step (hs : Fits Q A S) (h : Input ν X z μ Δ) (hu : UnitCovariance μ Δ)
    (hb : CollisionLaw μ Δ b) (hr : Rates ν z Δ b e k α γ)
    (hc : Room A S c) (hd : Vertical.Dyadic c)
    (ht : Q.M * |t| ≤ 1/16) (ht' : Q.M * |t| + S.total Q.M ≤ Q.T) (d : ℕ) (hε : 0 < ε) :
    ∀ᶠ p in spread, ∀ {P N : Legs}, Fresh A e c p.2.2 P N →
      P.length+N.length ≤ d → ∀ v : ℝ × ℝ,
      |mean p.1 (fun r => channel ν z (add S e Δ t r) e k v p.2 P N) -
        channel ν z S e k (advance e α t v) p.2 P N| ≤
          2 * size v * (cost Q A (k+k+2+d) * t^2 + ε) := by
  let l := k+k+2+d
  have hx := transfer hs h hu hb hc hd e (hr.high hc.pos) (hr.low hc.pos) ht ht' l (half_pos hε)
  have hy := transfer hs h hu hb hc hd e (hr.low hc.pos) (hr.high hc.pos) ht ht' l (half_pos hε)
  have hz := transfer hs h hu hb hc hd e (hr.mid hc.pos) (hr.mid hc.pos) ht ht' l hε
  have hx' := excess hs h hb hc e d (k+3) (k-1)
    (hr.excess.imp_right fun hv => Or.inl hv) t (half_pos hε)
  have hy' := excess hs h hb hc e d (k-1) (k+3)
    (hr.excess.imp_right fun hv => Or.inr hv) t (half_pos hε)
  filter_upwards [hx,hy,hz,Lower.spread_snd.eventually hx',Lower.spread_snd.eventually hy']
    with p h₁ h₂ h₃ h₄ h₅ P N hf hP v
  simp only [channel,mean_combine]
  refine combine_step ?_ ?_ ?_ v
  · exact discard (h₁ hf (by dsimp [l]; omega)) (h₄ hf hP)
  · have he := h₂ hf (by dsimp [l]; omega)
    rw [step,add_comm (γ * _)] at he
    exact discard he (h₅ hf hP)
  · exact h₃ hf (by dsimp [l]; omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
