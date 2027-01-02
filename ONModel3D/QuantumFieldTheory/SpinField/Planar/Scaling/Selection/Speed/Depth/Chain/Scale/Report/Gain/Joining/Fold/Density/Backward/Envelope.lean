module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Expand
import Mathlib.Tactic.Positivity

/-! One finite set of posterior operator bounds controls both the amplitude and the spatial tail of the conditional covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward

open Finset Reference PowerSeries WordJet
open Actual
open Actual.Update.Power (Pair Form extract)
open Actual.Jet (curve)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Potential.Posterior (Rule rule coefficient projection)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s n N : ℕ} {K : Channel (width m) A} {p : Letters A}
    {hc : Meet.Mixing.Interior K} {hp : ∀ S x, 0 < entries p S x}
    {g v : ℕ → Pair A s}

open Potential.Posterior (restrict crop norm_sum Paid Envelope)
open Reverse (normAt lift)
variable {q : Letters A} {M k d r a P : ℕ} {D B c : ℝ} {f : Word A n → Direction}

private theorem row_sum (hk : 0 < k) {j : ℕ} (hj : j ≤ d) {H : ℝ} (hH : 0 ≤ H)
    {G : ℕ → Word A N → ℝ} (h : ∀ i ≤ j, normAt q k (G i) ≤ H) :
    normAt q k (∑ i ∈ range (j+1), G i) ≤ (d+1:ℝ)*H := by
  refine (norm_sum q hk _ _).trans ((sum_le_card_nsmul _ _ _
    (fun i hi => h i (mem_range_succ_iff.mp hi))).trans ?_)
  rw [card_range,nsmul_eq_mul,Nat.cast_succ]
  exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hj) le_rfl) hH

theorem envelope (hk : 0 < k) (hb : 0 < B)
    (h : ∀ j ≤ d, Paid p q k r a P c B (node hc hp g v j))
    (hd : 0 ≤ D) (hf : Potential.Posterior.Envelope p d r D f) (hn : n ≤ N) :
    Potential.Posterior.Envelope q d k (((d:ℝ)+1)*(B*(1+n)^a*D)) (change hc hp g v hn f) := by
  intro j hj
  rw [expand]
  refine row_sum hk hj (by positivity) fun i hi => ?_
  exact ((h _ ((Nat.sub_le _ _).trans hj)).size hn _).trans
    (mul_le_mul_of_nonneg_left (hf i (hi.trans hj)) (by positivity))

theorem tail (hk : 0 < k) (hb : 0 < B)
    (h : ∀ j ≤ d, Paid p q k r a P c B (node hc hp g v j))
    (hd : 0 ≤ D) (hf : Potential.Posterior.Envelope p d r D f) (hn : n ≤ M) (hs : M ≤ N) (hm : P*(1+n) ≤ M) :
    Potential.Posterior.Envelope q d k (((d:ℝ)+1)*(B*Real.exp (-(c*M))*D))
      (change hc hp g v (hn.trans hs) f - crop hs (change hc hp g v hn f)) := by
  intro j hj
  have he : (fun x => coeff j
      ((change hc hp g v (hn.trans hs) f - crop hs (change hc hp g v hn f)) x)) =
      ∑ i ∈ range (j+1), restrict A (node hc hp g v (j-i)) hn hs (fun x => coeff i (f x)) := by
    simp only [Pi.sub_apply,map_sub]
    change (fun x => coeff j (change hc hp g v (hn.trans hs) f x)) -
      lift hs (fun x => coeff j (change hc hp g v hn f x)) = _
    rw [expand,expand,map_sum,← sum_sub_distrib]
    rfl
  rw [he]
  refine row_sum hk hj (by positivity) fun i hi => ?_
  exact ((h _ ((Nat.sub_le _ _).trans hj)).tail hn hs hm _).trans
    (mul_le_mul_of_nonneg_left (hf i (hi.trans hj)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward
end
