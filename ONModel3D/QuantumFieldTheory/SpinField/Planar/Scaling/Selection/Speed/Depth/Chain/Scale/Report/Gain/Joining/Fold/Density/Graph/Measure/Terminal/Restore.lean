module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Terminal.Clip
import Mathlib.Tactic.Positivity

/-! Remove the exterior cutoff on both sides of the same law comparison. The accuracy is paid at the enlarged depth, without any per-letter payment for the old word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Terminal

open Finset TreeJet WordJet
open WordJet.Refine (triangle)
open Real (exp)
open scoped Classical

variable {A ι E : Type} [Fintype A] [Fintype ι] [DecidableEq ι] [Fintype E] {S : Finset Site}
    {I : ι → Type} [∀ i, Fintype (I i)]
    {J : ι → Type} [∀ i, Fintype (J i)]
    {Q : Model (↥S → A)} {k : ℕ} {r s M B η δ τ : ℝ}
    {U : ι → Set Site} {T : ∀ i, Kernel (↥S → A) (I i)}
    {V : ∀ i, Kernel (↥S → A) (J i)}
    {u : ∀ i, J i → Direction} {v : ∀ i, I i → Direction}
    {P : Kernel (↥S → A) E} {a : E → Direction}
    {W : Set Site} {Y : (↥S → A) → Direction}


open Reconcile.Bundle (Permits)
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
variable {j n b : ℕ} {σ H G D F L : ℝ}
set_option maxHeartbeats 1250000 in
theorem restore (hj : 2 ≤ j) (hH : 0 ≤ H) (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hn : Fintype.card ι ≤ n) (hp : Permits n j H (2+F) D)
    (hm : High k b F (n*H) L)
    (hq : Q.price (Kernel.reveal id) k 4 ≤ exp (L*j)^4)
    (ha : Q.Faithful (P.join (Kernel.independent T)) k (Arm.test σ k j) δ (exp (-D*j)))
    (hd : Pairwise fun i l => Disjoint (U i) (U l))
    (hw : ∀ i, Disjoint (U i) W) (hl : Located P W)
    (hb : (∑ o, Q.charge P o * testNorm k 1 (a o)^b) ≤ exp (F/2*j)^b)
    (h : ∀ i, Relay.Positive.Leg Q (T i) (V i) (U i) k 1 (exp (H*j)) (exp (-D*j)) (u i) (v i)) :
    testNorm k 1 (Q.law (report P a * ∏ i, report (T i) (v i)) -
      Q.law (report P a * ∏ i, report (V i) (u i))) ≤ exp (-(j:ℝ)) := by
  let f := fun o => Crop.cut 1 F k j 1 (a o)
  have hf (o) : testNorm k 1 (f o) ≤ exp (F*j) := by
    simpa only [pow_one,mul_one] using Crop.cut_bound (le_refl (1:ℝ)) F k j 1 (a o)
  have h₀ := hm j Q P a _ hq (Replacement.uniform Q (Real.exp_pos _).le
    (price T hH hn fun i => (h i).bound)) hb
  have h₁ := direct hH hσ hσ' hδ hδ' hn hp ha hd hw (hl.guard f (Real.exp_pos _).le hf) hf h
  have h₂ := hm j Q P a _ hq (Replacement.uniform Q (Real.exp_pos _).le
    (price V hH hn fun i => (h i).price)) hb
  rw [← neg_sub,map_neg_eq_map] at h₂
  exact (triangle ..).trans ((add_le_add h₀
    ((triangle ..).trans (add_le_add h₁ h₂))).trans (small hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Terminal
end
