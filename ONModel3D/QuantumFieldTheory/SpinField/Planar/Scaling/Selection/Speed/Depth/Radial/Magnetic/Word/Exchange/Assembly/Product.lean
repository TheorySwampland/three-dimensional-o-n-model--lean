module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Reference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move each of two words onto the same ordered family of outer records. Only one product of fixed per-letter prices is paid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly

open Finset TreeJet WordJet PowerSeries
open WordJet.Refine (triangle)
open scoped Classical

variable {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {S : Finset Site} {Q : Model (↥S → A)}
    {I J O : ι → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] [∀ i, Fintype (O i)]
    {k : ℕ} {r δ τ ε H : ℝ}
    {U : ι → Set Site} {T : ∀ i, Kernel (↥S → A) (I i)}
    {P : ∀ i, Kernel (↥S → A) (J i)} {V : ∀ i, Kernel (↥S → A) (O i)}

theorem widen {Y Z : Type} [Fintype Y] [Fintype Z]
    {a : Kernel (↥S → A) Y} {b : Kernel (↥S → A) Z} {E : Set Site}
    (h : Passage Q k r δ τ E a b) (he : τ ≤ ε) : Passage Q k r δ ε E a b := by
  refine ⟨h.annulus,h.input,h.positive,?_⟩
  intro v hv
  obtain ⟨z,hz⟩ := h.replacement v hv
  exact ⟨z,le_trans hz he⟩

set_option maxHeartbeats 1500000 in
theorem product (hp : ∀ i, Passage Q k r δ τ (U i) (T i) (P i))
    (hv : ∀ i, Passage Q k r δ τ (U i) (T i) (V i))
    (ha : Q.Faithful (Kernel.independent T) k r δ τ)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (ht : 0 ≤ τ) (he : τ ≤ ε) (hH : 1 ≤ H)
    (f : ∀ i, J i → Direction) (g : ∀ i, O i → Direction)
    (hf : ∀ i y, testNorm k r (f i y) ≤ 2*H)
    (hg : ∀ i y, testNorm k r (g i y) ≤ 2*H)
    (hs : Pairwise fun i j => Disjoint (U i) (U j))
    (hc : ∀ i, Q.fare (T i) k r (Q.predict (T i) (P i) k r δ (f i) -
      Q.predict (T i) (V i) k r δ (g i)) ≤ ε) :
    testNorm k r (Q.law (∏ i, report (P i) (f i)) - Q.law (∏ i, report (V i) (g i))) ≤
      ε*(18*H)^(Fintype.card ι+1) + ε*(18*H)^(Fintype.card ι+1) := by
  let v := fun i => Q.predict (T i) (V i) k r δ (g i)
  have ha' : Q.Faithful (Kernel.independent T) k r δ ε := by
    intro x K hK hx
    exact (ha x K hK hx).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he hK))
  have h₁ : 3 ≤ 6*H := by linarith only [hH]
  have hb (i y) : testNorm k r (v i y) ≤ 6*H :=
    (Q.predict_bound _ _ hd hu _ (hg i) y ((hv i).positive y)).trans_eq (by ring)
  have h₀ : 2*H ≤ 6*H/3 := by linarith
  have h₂ := reprice (fun i => widen (hp i) he) ha' hd hu (ht.trans he) h₁ f v
    (fun i y => (hf i y).trans h₀) hb hs hc
  have h₃ := reprice (fun i => widen (hv i) he) ha' hd hu (ht.trans he) h₁ g v
    (fun i y => (hg i y).trans h₀) hb hs (fun i => by
      change Q.fare (T i) k r (v i-v i) ≤ ε
      simpa only [sub_self,Model.fare,Pi.zero_apply,map_zero,mul_zero,sum_const_zero] using ht.trans he)
  rw [← neg_sub,map_neg_eq_map] at h₃
  rw [show 18*H=3*(6*H) by ring]
  exact (triangle ..).trans (add_le_add h₂ h₃)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly
end
