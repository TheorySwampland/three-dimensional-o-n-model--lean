module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Endpoint

/-! The projected frozen readings at all suborders and normal labels, with a
single exceptional set on the report tree. The amplification pays for the number of subsets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset MeasureTheory Report Schatten


namespace Trial

variable {N : ℕ+} {S : Finset Site} {K r : ℕ}

/-- Scale after projecting a frozen subtable. -/
def fixedSize (r : ℕ) (m : ℝ) := 2^r * baseSize r * m

theorem fixedSize_pos (e : Fin r) {m : ℝ} (hm : 0 < m) : 0 < fixedSize r m := by
  have hr : 0 < r := (Nat.zero_le e.val).trans_lt e.isLt
  unfold fixedSize baseSize
  positivity

namespace Slice

variable {T : Trial N S K r} {a δ d c m : ℝ} (s : T.Slice a δ) {ξ : Record K}
    {e : Fin r} {B : Finset (Fin r)} {z : Index T.R}

def Hold (m : ℝ) (ξ : Record K) (e : Fin r) (z : Index T.R) (B : Finset (Fin r)) : Prop :=
  s.ready ξ →
    let b := fixedSize r m * factor e (Index.width z ^ (1/500:ℝ)) B
    let X := fun _ : ℕ => T.Z (T.E (s.lo ξ) ξ) e (T.region z) B
    T.Current ξ (s.inside ξ) X b ∧ T.Cost ξ (s.inside ξ) X b

theorem hold_one (ha : 1 ≤ a) (hd : 0 < d) (hstep : 2*δ*a ≤ d^2)
    (hs : 100000*d*a^4 ≤ (r:ℝ)⁻¹ ^ 3) (hc : Projection c) (hc₀ : 0 ≤ c) (hm : 0 < m)
    (hm' : c ≤ m) (e : Fin r) (B : Finset (Fin r)) (z : Index T.R) :
    Usually T.tree (fun ξ => s.Hold m ξ e z B) (m⁻¹^2000 * factor e (Index.width z ^ 3) B) := by
  have hz := Index.pos z
  let b := fixedSize r m * factor e (Index.width z ^ (1/500:ℝ)) B
  have hb : 0 < b := mul_pos (fixedSize_pos e hm) (factor_pos _ _ (by positivity))
  obtain ⟨C,hC,h₁⟩ := hc s (s.read e z B) (s.read_tame e z B) (s.read_known e z B)
  refine (Usually.label (X := fun ξ => Schatten.norm (7/2) (C ξ)) (pow_pos hb 2)
    (inv_nonneg.mpr hm.le) hz.le (Index.le z) ?_).imp fun ξ hξ h => ?_
  · refine h₁.trans (le_trans (b := c * (2^r * baseSize r *
      factor e (Index.width z ^ (1/200:ℝ)) B)^2) (mul_le_mul_of_nonneg_left ?_ hc₀) ?_)
    · exact Tree.moment_le_of_le (by norm_num) (fun ξ => by
        rw [abs_of_nonneg (norm_nonneg _ _)]
        exact s.read_bound e z B ha hd hstep hs ξ) (sq_nonneg _)
    let u := Index.width z
    have he : factor e (u^(1/200:ℝ)) B ^ 2 ≤
        factor e (u^(1/500:ℝ)) B ^ 2 * factor e (u^(1/500:ℝ)) B := by
      rw [sq,sq,factor_mul,factor_mul,factor_mul,← Real.rpow_add hz,← Real.rpow_add hz,
        ← Real.rpow_add hz]
      exact factor_rpow _ _ hz (Index.le z) (by norm_num)
    let A := 2^r * baseSize r
    calc
      _ = c * (A^2 * factor e (u^(1/200:ℝ)) B ^ 2) := by rw [mul_pow]
      _ ≤ m * (A^2 * (factor e (u^(1/500:ℝ)) B ^ 2 * factor e (u^(1/500:ℝ)) B)) :=
        mul_le_mul hm' (mul_le_mul_of_nonneg_left he (sq_nonneg _)) (by positivity) hm.le
      _ = b^2 * (m⁻¹ * factor e (Index.width z ^ (1/500:ℝ)) B) := by
        unfold b fixedSize A u
        field_simp
  have h₂ := hC ξ
  have he : s.read e z B ξ = T.Z (T.E (s.lo ξ) ξ) e (T.region z) B := ite_eq_left h
  have h₃ := h₂.current
  have h₄ := h₂.lost
  simp only [he] at h₃ h₄
  refine ⟨⟨C ξ,h₂.pos,hξ,h₃⟩,?_⟩
  exact (norm_mono (by norm_num) (Matrix.posSemidef_sum _ fun k _ =>
    frame_pos T.reg (T.loss_int k) (T.loss_pos k) (T.tame_Z _ _ _ _) _ _) h₄).trans hξ

def All (m : ℝ) (ξ : Record K) : Prop :=
  s.ready ξ → ∀ (e : Fin r) (z : Index T.R),
    T.Frozen ξ (s.inside ξ) (s.lo ξ) e (T.region z) (Index.width z ^ (1/500:ℝ)) (fixedSize r m)

theorem hold (ha : 1 ≤ a) (hd : 0 < d) (hstep : 2*δ*a ≤ d^2)
    (hs : 100000*d*a^4 ≤ (r:ℝ)⁻¹ ^ 3) (hc : Projection c) (hc₀ : 0 ≤ c) (hm : 0 < m)
    (hm' : c ≤ m) :
    Usually T.tree (s.All m) (r * (2^r * (m⁻¹^2000 * 128))) := by
  have h₁ (e : Fin r) (B : Finset (Fin r)) :
      Usually T.tree (fun ξ => ∀ z, s.Hold m ξ e z B) (m⁻¹^2000 * 128) := by
    refine Usually.index T.Rpos (by positivity)
      (s.hold_one ha hd hstep hs hc hc₀ hm hm' e B) ?_
    intro h i j ξ ht
    simp only [Hold,T.Z_irrel h (T.region j) (T.region i),factor,ite_eq_right h] at ht ⊢
    exact ht
  have h₂ := Usually.each fun e => Usually.each (h₁ e)
  rw [Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h₂
  exact h₂.imp fun ξ hξ h e z B => hξ e B z h

end Slice
end Trial

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
