module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mixture.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Color.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Influence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The diagonal loss of a power of the total variation is small. The
separated pair budget can be taken arbitrarily close to the square of
the half-order moment, at the cost of a constant fixed for the whole
space of directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Mixture

open Reference MeasureTheory Stress QFTInfra.Foundation
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {m p r : ℕ}
    {Δ a κ : ℝ} {φ : Group3 →* Equiv.Perm A} {K : Channel (width m) A}
    {V : Field 2 → A → ℝ}

open Meet.Restart.Tagged.Omit (Influence)

theorem joint (hc : Meet.Mixing.Interior K) (hμ : ConformalLaw μ Δ)
    (hp : 0 < p) (hr : 0 < r) (hk : Influence K κ) (hκ : 0 ≤ κ)
    (hV : Tangent μ a φ V) (W : Reader A) {Y : ℝ} (hY : 0 ≤ Y)
    (hpair : ∀ i j : ↥K.cell, (r:ℝ) ≤ ‖i.val - j.val‖ →
      (∫ ω, Real.sqrt ((X Δ m i.val V ω)^p) * Real.sqrt ((X Δ m j.val V ω)^p)
        ∂μ.toMeasure) ≤ Y) :
    B μ p (G Δ K W V) ≤ κ^p * ((r^3:ℕ):ℝ)^p *
      ((2:ℝ)^p * (width m:ℝ)^3 * B μ p V +
       ((width m:ℝ)^3)^(2*p) * ((width m:ℝ)^3)^2 * Y) := by
  let x (i : ↥K.cell) := X Δ m i.val V
  have hdiag := Color.integral (x := x) Subtype.val Subtype.val_injective hr hp (volume hc)
    (B_nonneg μ p V) hY (fun i => integrable_X hμ hV m p i.val)
    (fun i _ => variation_nonneg V _) (fun i => (diagonal hμ hV m p i.val).le) hpair
  have hi : Integrable (fun ω => (∑ i, x i ω)^p) μ.toMeasure := by
    obtain ⟨C,hC⟩ := hV.bounded
    have hm : Measurable (Variation V) := Finset.measurable_sum _ fun b _ => (hV.measurable b).abs
    have hm' : Measurable (fun ω => ∑ i, x i ω) :=
      Finset.measurable_sum _ fun i _ => hm.comp (child_measurable Δ m i.val)
    refine (integrable_const ((∑ _ : ↥K.cell, C)^p)).mono' (hm'.pow_const p).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    have hn (i : ↥K.cell) : 0 ≤ x i ω := variation_nonneg V _
    rw [norm_pow,Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => hn i))]
    exact pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => hn i))
      (Finset.sum_le_sum fun _ _ => hC _) p
  refine le_trans (b := ∫ ω, κ^p * (∑ i, x i ω)^p ∂μ.toMeasure) ?_ ?_
  · refine integral_mono_of_nonneg (.of_forall fun ω => pow_nonneg (variation_nonneg _ _) p)
      (hi.const_mul _) (.of_forall fun ω => ?_)
    dsimp only
    rw [← mul_pow]
    exact pow_le_pow_left₀ (variation_nonneg _ _) (variation_bound Δ K W V hκ hk hV.centered ω) p
  rw [integral_const_mul,mul_assoc (κ^p)]
  exact mul_le_mul_of_nonneg_left hdiag (by positivity)

theorem step (hc : Meet.Mixing.Interior K) (hμ : ConformalLaw μ Δ)
    (hp : 2 ≤ p) (hr : 0 < r) (hk : Influence K κ) (hκ : 0 ≤ κ)
    (hs : (16*(r:ℝ)^3)*κ*(width m:ℝ)^(3/2:ℝ) ≤ 1)
    (hsep : ∀ ε > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ V, Tangent μ a φ V →
      ∀ i j : ↥K.cell, (r:ℝ) ≤ ‖i.val-j.val‖ →
        (∫ ω, Real.sqrt ((X Δ m i.val V ω)^p) * Real.sqrt ((X Δ m j.val V ω)^p)
          ∂μ.toMeasure) ≤ ε*B μ p V + C*R μ p V)
    (W : Reader A) :
    ∃ C ≥ (0:ℝ), ∀ V, Tangent μ a φ V →
      B μ p (G Δ K W V) ≤ (1/2:ℝ)^p * B μ p V + C * R μ p V := by
  let D := (width m:ℝ)^3
  let L := κ^p * ((r^3:ℕ):ℝ)^p
  let P := L * (D^(2*p)*D^2)
  have hP : 0 ≤ P := by unfold P L D; positivity
  have hp' : 0 < p := (by decide : 0 < 2).trans_le hp
  obtain ⟨ε,hε,hε'⟩ := absorb hP hp'
  obtain ⟨C,hC,h⟩ := hsep ε hε
  refine ⟨P*C,mul_nonneg hP hC,fun V hV => ?_⟩
  have hb := B_nonneg μ p V
  have hu := joint hc hμ hp' hr hk hκ hV W
    (add_nonneg (mul_nonneg hε.le hb) (mul_nonneg hC (R_nonneg μ p V))) (h V hV)
  have hs' : L*(2:ℝ)^p*D + P*ε ≤ (1/2:ℝ)^p :=
    (add_le_add (saving hp hκ hs) le_rfl).trans hε'
  refine hu.trans ?_
  refine le_trans (b := (L*(2:ℝ)^p*D + P*ε)*B μ p V + P*C*R μ p V) ?_
    (add_le_add (mul_le_mul_of_nonneg_right hs' hb) le_rfl)
  unfold P L D
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Mixture
end
