module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Slice.Compare
import Mathlib.Tactic.Abel

/-! The normalized lifted basis and the potential derivative have
the same increment in every stationary quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark.Slice

open Module MvPowerSeries Reference.Action Reference.Action.Series Finset IsLocalRing

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [CommRing B] [Algebra ℝ B]
    {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
    (φ : MvPowerSeries ι ℝ →ₐ[ℝ] B) {M : ℕ}
    (ht : maximalIdeal (MvPowerSeries ι ℝ)^(M+1) ≤ RingHom.ker φ.toRingHom)
    {T : Module.End (MvPowerSeries ι ℝ) (Series ι E)} {P : Module.End ℝ E}
    {δ : E →ₗ[ℝ] V} {J : ι → Dual ℝ E}
    {U : ι → E} {x w : ι → Series ι E} {b c : Matrix ι ι (MvPowerSeries ι ℝ)}

include ht in
theorem unique
    (ht₀ : ∀ v, term 0 (T v) = P (term 0 v))
    (hk : ∀ _ : ι, ∀ z, δ z = 0 → ∀ d, δ (Shift.piece T d z) = 0)
    (hr : (∀ z, δ z = 0 → δ (P z) = 0) →
      ∀ (y : E) (u : ι → ℝ), (∀ i, J i y = 0) →
      δ (P y - y) = δ (∑ i, u i • U i) → δ y = 0 ∧ u = 0)
    (hw : ∀ j, term 0 (w j) = U j)
    (hp : ∀ i j, evaluate (J i) (x j) = evaluate (J i) (w j))
    (hc : ∀ i j, constantCoeff (c i j) = 0)
    (hv : ∀ j, T (w j) = w j + ∑ i, b i j • w i)
    (he : ∀ j (g : Dual ℝ V), φ (evaluate (g.comp δ) (T (x j))) =
      φ (evaluate (g.comp δ) (x j + ∑ i, c i j • x i))) :
    (∀ j (g : Dual ℝ V), φ (evaluate (g.comp δ) (x j)) =
      φ (evaluate (g.comp δ) (w j))) ∧ ∀ i j, φ (c i j) = φ (b i j) := by
  let u i := x i - w i
  let d := c - b
  have hJ (i j) : evaluate (J i) (u j) = 0 := by
    unfold u
    rw [map_sub,hp,sub_self]
  have hstep (j) :
      u j + (∑ i, c i j • u i) + (∑ i, d i j • w i) =
        (x j + ∑ i, c i j • x i) - (w j + ∑ i, b i j • w i) := by
    simp only [u,d,Matrix.sub_apply,smul_sub,sub_smul,sum_sub_distrib]
    abel
  have h (j) (g : Dual ℝ V) : φ (evaluate (g.comp δ) (T (u j))) =
      φ (evaluate (g.comp δ) (u j + (∑ i, c i j • u i) + ∑ i, d i j • w i)) := by
    rw [hstep,← hv]
    unfold u
    rw [map_sub,map_sub,map_sub,map_sub,map_sub,he]
  obtain ⟨hg,hb⟩ := compare φ ht ht₀ hk hr hw hJ hc (b := d) h
  constructor
  · intro j g
    simpa only [u,map_sub,sub_eq_zero] using hg j g
  · intro i j
    simpa only [d,Matrix.sub_apply,map_sub,sub_eq_zero] using hb i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark.Slice
end
