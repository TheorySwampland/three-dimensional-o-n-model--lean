module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Restore
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Represent
import Mathlib.Tactic.Abel

/-! Truncate the representative and each primitive before summing over
the volume. The bound on the primitives is charged only to the tails. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Meet.Reading (Hilbert)
open Meet.Taylor (table logChange loss)
open Meet.Restart.Layer (translate)
open Feedback (summed)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {p q : Letters A} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S x, 0 < entries q S x} {hh : Homogeneous q}
    {m s n a N I k i j : ℕ} {c d D b M κ : ℝ}
    {f g H : ∀ r, Word A r → ℝ}

structure Gauge (P : Precision) (hh : Homogeneous q) (k i : ℕ) (F : Word A s → ℝ) : Prop where
  localize : ∃ (z : ℝ) (B : ↥(box 1) → Word A s → ℝ),
    NormLE q k (P.err i) ((Hilbert.tests q).expand (box s) F -
      (z • (Hilbert.tests q).one + flow hh (fun u => (Hilbert.tests q).expand (box s) (B u))))

theorem partial_flow (hh : Homogeneous q) (hk : 2 ≤ k) (hb : 0 < b)
    (hM : M*exp (-(b*s)) ≤ P.E) (hs : 1 ≤ s) (hw : Within P s)
    {Z : ↥(box 1) → ∀ r, Word A r → ℝ} (hZ : ∀ u, Decays q k b M (Z u)) :
    NormLE q k (P.err 2)
      (flow hh (fun u => summed q (Z u)) -
       flow hh (fun u => (Hilbert.tests q).expand (box s) (partialWord (Z u) s))) := by
  have hk' : 1 ≤ k := by omega
  rw [flow_sub,flow,← P.err_next 1]
  refine (NormLE.sum univ hk' (D := P.err 1) ?_).mono ?_
  · intro u _
    have he := layers_tail hk hb (hZ u) (s+1)
    rw [← partial_expand] at he
    have h₀ := he.mono (M := P.E) ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.le_succ s)) hb.le))) (hZ u).nonneg).trans hM)
    exact ((h₀.shift hh u.val).sub h₀ hk').mono
      (by simpa only [P.err_zero] using! P.err_plus 0 0)
  · rw [card_univ,Fintype.card_coe]
    exact mul_le_mul_of_nonneg_right (hw.lower hs).volume (P.err_nonneg _)

omit [Fintype A] [MeasurableSingletonClass A] in
private theorem add_back {U V X Y : Hilbert q} {u v : ℝ}
    (h : NormLE q k u (X - (U+V))) (hv : NormLE q k v (V-Y)) (hk : 1 ≤ k) :
    NormLE q k (u+v) (X - (U+Y)) := by
  convert h.add hv hk using 1
  abel

theorem Sufficient.gauge {y e : ℝ} (h : Sufficient P k I s d D)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (hs : 1 ≤ s) (hw : Within P s)
    (hf : Decays p (2*I) d D f) (hg : Decays q (2*I) d D g)
    (hc : ∀ r ≤ s, Parcel P (table p hp (box r)) (table q hq (box r)) k 16)
    (hy : y ≤ P.H) (he : 0 < e) (ht : exp (-(e*s)) ≤ P.E)
    (hH : Decays q ((P.reserve+1)*k) e y H)
    (hb : 0 < b) (hM : M*exp (-(b*s)) ≤ P.E)
    (hZ : Couple.Shifts hh k b M (summed q (Relative.variation p q f g) - summed q H)) :
    Gauge P hh k 24 (trimmed P f s - trimmed P g s - trimmed P H s) := by
  have hk : 1 ≤ k := le_trans (by decide) h.order
  have h₁ := h.sharp hp hq hw hf hc
  have h₂ := h.trim hq hw hg
  have h₃ := trim_origin hq h.order he hy hH hw.length ht
  have h₄ := ((h₁.sub h₂ hk).mono (P.err_plus 21 3)).sub h₃ hk
  rw [sub_sub_sub_comm (summed q (sharpen p q f)),sub_sub_sub_comm (summed q (sharpen p q f) - summed q g),
    ← sum_variation hp hq h.index h.rate hf hg,
    (Hilbert.tests q).expand_sub,(Hilbert.tests q).expand_sub] at h₄
  obtain ⟨z,Z,hZ,hEq⟩ := hZ
  refine ⟨⟨z,fun u => partialWord (Z u) s,?_⟩⟩
  have hu := partial_flow hh h.order hb hM hs hw hZ
  change summed q (Relative.variation p q f g) - summed q H =
    z • (Hilbert.tests q).one + flow hh (fun u => summed q (Z u)) at hEq
  rw [hEq] at h₄
  exact (add_back h₄.reverse hu hk).mono
    ((add_le_add (P.err_plus 22 3) le_rfl).trans (P.err_plus 23 2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
