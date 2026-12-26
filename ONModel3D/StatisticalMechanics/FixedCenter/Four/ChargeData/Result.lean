module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.ChargeData.Diagonal

/-! Charge data for the variance estimate. The real penalized
pair is bounded by the virtual pair. Enlarging the physical field at the
selected pendants controls both the plane and its diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.ChargeData

open Finset MeasureTheory Moderate
open Moderate.Coupling (Distinct)
open scoped InnerProductSpace

variable {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T] {N : ℕ+}
  {β s h t : ℝ} {p : Site →+ T} {a b c d : Fin N}

open Cost (signal diagTest pairTest mag kernel plane triple)
open Pivot (f J u lift)
open Wick (mass)

open Chance (selected)

theorem pair (hβ : 0 ≤ β) (p : Site →+ T) (hd : Distinct a b c d) (hs : 0 ≤ s)
    (hh : 0 ≤ h) : Quote.Pair hd.ab (pendantAction β p a b s h) c d h := by
  intro i j _
  refine Cost.pair_input hd.ab p hβ hs hh c d i j ?_ ?_ ?_
  · intro S x k
    have A := Pivot.model hβ p hd hs h S x
    rw [mix_pair β p hd.ab]
    exact (A.chain (.inr i) (.inr j) (.inr k)).1
  · intro S x k
    have A := Pivot.model hβ p hd hs h S x
    rw [mix_pair β p hd.ab, mix_kernel β p hd]
    obtain ⟨_, h₁, h₂, h₃⟩ := A.chain (.inr i) (.inr j) (.inr k)
    exact (h₁.trans_eq h₂).trans h₃
  · intro S x
    have A := Pivot.model hβ p hd hs h S x
    have ha := Pivot.f_flat_first β p b s h hd.ac S x
    have hu := A.H_le ha hd.ab (Pivot.u_nonneg a hh) (.inr i) (.inr j)
    rw [Pivot.sum_u] at hu
    simp only [mix_triple β p hd, mix_pair β p hd.ab]
    exact hu

theorem plane_le_aux (hβ : 0 ≤ β) (p : Site →+ T) (hd : Distinct a b c d) (hs : 0 ≤ s)
    (hh : 0 ≤ h) {w : T → ℝ} (hw : ∀ k, h ≤ w k) (S : Finset T) (i j : S) (x : S → ℝ) :
    Price.mix S (Record.law (pendantAction β p a b s h)) (signal c)
        (plane hd.ab (pendantAction β p a b s h) univ i j) x ≤ Form.q β p a b s h c S w i j x := by
  rw [mix_plane β p hd]
  have A := Pivot.model hβ p hd hs h S x
  have ha := Pivot.f_flat_first β p b s h hd.ac S x
  exact A.M_ge ha (Pivot.u_nonneg a hh) (Pivot.u_le_lift a hw) (.inr i) (.inr j)

theorem plane_le (hβ : 0 ≤ β) (p : Site →+ T) (hd : Distinct a b c d) (hs : 0 ≤ s)
    (hh : 0 ≤ h) (ht : 0 < t) (r : T → Bool) (i j : selected r) (x : selected r → ℝ) :
    Price.mix (selected r) (Record.law (pendantAction β p a b s h)) (signal c)
        (plane hd.ab (pendantAction β p a b s h) univ i j) x ≤
      Form.q β p a b s h c (selected r) (Chance.source h t r) i j x := by
  refine plane_le_aux hβ p hd hs hh (fun k => ?_) _ _ _ _
  rw [Chance.source]
  exact le_add_of_nonneg_right (by split_ifs; exact ht.le; exact le_rfl)

theorem harmonic_le (hβ : 0 ≤ β) (p : Site →+ T) (hd : Distinct a b c d) (hs : 0 ≤ s)
    (hh : 0 ≤ h) (ht : 0 < t) (r : T → Bool) (i : selected r) (x : selected r → ℝ) :
    Price.mix (selected r) (Record.law (pendantAction β p a b s h)) (signal c)
        (Cost.harmonic hd.ab (pendantAction β p a b s h) univ i) x ≤
      Form.q β p a b s h c (selected r) (Chance.source h t r) i i x := by
  have he : Cost.harmonic hd.ab (pendantAction β p a b s h) univ i =
      plane hd.ab (pendantAction β p a b s h) univ i i := by
    funext σ
    simp only [Cost.harmonic, plane, sq]
  rw [he]
  exact plane_le hβ p hd hs hh ht r i i x

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.ChargeData
end
