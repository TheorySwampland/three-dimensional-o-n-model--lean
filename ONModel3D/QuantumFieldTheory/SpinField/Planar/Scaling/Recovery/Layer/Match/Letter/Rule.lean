module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Letter.Local

/-! Applying a fixed table to a tuple of measured signals. All
comparisons use the full variation of a probability row, so
the number of output letters does not enter the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Draw

open MeasureTheory StatisticalMechanics
open UniqueCFT.Report (Law)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (State)
open Letter (Sensor)
local notation "Ω" => SpinConfiguration 2

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
  {T : (I → ℝ) → Law B} {K : ℝ}

def variation (p q : Law B) := ∑ b, |p.mass b - q.mass b|

structure Stable (T : (I → ℝ) → Law B) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  bound : ∀ x y, variation (T x) (T y) ≤ K * ‖y - x‖

theorem variation_triangle (p q r : Law B) : variation p r ≤ variation p q + variation q r := by
  rw [variation,variation,variation,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _

theorem variation_bind (p : Law A) (F : A → Law B) (q : Law B) :
    variation (p.bind F) q ≤ p.mean (fun a => variation (F a) q) := by
  rw [show p.mean (fun a => variation (F a) q) = ∑ b,
    p.mean (fun a => |(F a).mass b-q.mass b|) from
    p.mean_sum _ (fun b a => |(F a).mass b-q.mass b|)]
  refine Finset.sum_le_sum fun b _ => ?_
  have h := p.abs_mean_le (fun a => (F a).mass b - q.mass b)
  rwa [p.mean_sub,p.mean_const] at h

theorem norm_sub_le_sum (x y : I → ℝ) : ‖y - x‖ ≤ ∑ i, |x i - y i| := by
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
    fun i => ?_
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_sub_comm]
  exact Finset.single_le_sum (f := fun d => |x d-y d|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem Stable.bind (h : Stable T K) (p : Law A) (X : A → I → ℝ) (y : I → ℝ) :
    variation (p.bind (fun a => T (X a))) (T y) ≤
      K * ∑ i, p.mean (fun a => |X a i - y i|) := by
  refine (variation_bind ..).trans ?_
  rw [← p.mean_sum _ (fun i a => |X a i-y i|),← p.mean_const_mul]
  exact p.mean_mono fun a => (h.bound (X a) y).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le_sum (X a) y) h.nonneg)

variable {c : Site} {L : ℕ} {P : Sensor A c L} {Q : Sensor B c L}
  {π : State} {i : Site} {η ξ : ℝ} {d : Ω → ℝ} {X : A → I → ℝ} {Y : Ω → I → ℝ}

theorem Stable.transfer (h : Stable T K)
    (hy : ∀ u, Integrable (fun σ => Y σ u) π.toMeasure)
    (hd : Integrable d π.toMeasure) (he : (∫ σ, d σ ∂π.toMeasure) ≤ η)
    (ht : ∀ σ, variation (T (Y σ)) (Q.read σ i) ≤ d σ)
    (hx : ∀ u, (∫ σ, error P i (fun a => X a u) (fun τ => Y τ u) σ ∂π.toMeasure) ≤ ξ) :
    (∫ σ, variation ((P.read σ i).bind fun a => T (X a)) (Q.read σ i)
      ∂π.toMeasure) ≤ K * (Fintype.card I * ξ) + η := by
  let R : Band.Tree B A c L := ⟨P,fun _ a => T (X a)⟩
  have hi (u : I) (_ : u ∈ Finset.univ) := integrable_error P π i (fun a => X a u) (hy u)
  refine (integral_mono ((R.output.distance_test Q i).integrable π.toMeasure)
    (((integrable_finsetSum _ hi).const_mul K).add hd) ?_).trans ?_
  · intro σ
    exact (variation_triangle _ (T (Y σ)) _).trans
      (add_le_add (h.bind (P.read σ i) X (Y σ)) (ht σ))
  rw [integral_add' ((integrable_finsetSum _ hi).const_mul K) hd,integral_const_mul,integral_finsetSum _ hi]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((Finset.sum_le_card_nsmul _ _ ξ (fun u _ => hx u)).trans_eq
    (by rw [Finset.card_univ,nsmul_eq_mul])) h.nonneg) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Draw
end
