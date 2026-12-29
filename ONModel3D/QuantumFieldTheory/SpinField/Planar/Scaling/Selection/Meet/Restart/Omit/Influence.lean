module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask.Pass.Height
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A change in one fine letter costs a single stencil
coefficient, even after regularization and the full output table.
Its effect times the square root of the cell volume tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit

open Reference MeasureTheory Filter Critical
open Recovery.Letter Recovery.Layer.Match Recovery.Letter.Restart.Mask
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Topology

variable {A J : Type} [Fintype A] [Fintype J] {m b : ℕ}

def Influence (K : Channel b A) (κ : ℝ) : Prop :=
  ∀ (i : ↥K.cell) (x y : ↥K.cell → A), (∀ j, j ≠ i → x j = y j) →
    ∑ a, |(K.rule x).mass a - (K.rule y).mass a| ≤ κ

omit [Fintype A] in
private theorem reading {W Δ : ℝ} {w : Site → ℝ}
    (hw : ∀ i ∈ box m, |w i| ≤ W / (width m:ℝ)^3) (j : Fin 2) (a : A × Tag.Bits)
    (i : ↥((box m).erase 0)) (x y : ↥((box m).erase 0) → A × Tag.Bits)
    (hxy : ∀ k, k ≠ i → x k = y k) :
    |Draw.reading m Tag.mark ((width m:ℝ)^Δ) (Recovery.Letter.Restart.Mask.weight w) j (pad a y) -
      Draw.reading m Tag.mark ((width m:ℝ)^Δ) (Recovery.Letter.Restart.Mask.weight w) j (pad a x)| ≤
        2 * Noise.height W Δ m := by
  obtain ⟨hi,hi'⟩ := Finset.mem_erase.mp i.property
  let d : ↥(box m) := ⟨i.val,hi'⟩
  rw [Draw.reading,Draw.reading,Draw.sample,Draw.sample,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
  · have hz : 0 ≤ (width m:ℝ)^Δ := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hs : |Tag.mark j (pad a y d) - Tag.mark j (pad a x d)| ≤ 2 := by
      simpa only [Tag.abs_mark,one_add_one_eq_two] using
        abs_sub (Tag.mark j (pad a y d)) (Tag.mark j (pad a x d))
    rw [← mul_sub,abs_mul,abs_mul,abs_of_nonneg hz,mul_comm 2]
    have hu : |Recovery.Letter.Restart.Mask.weight w d.val| ≤ W / (width m:ℝ)^3 := by
      simpa only [Recovery.Letter.Restart.Mask.weight,d,ite_eq_right hi] using hw i.val hi'
    exact mul_le_mul (mul_le_mul_of_nonneg_right hu hz) hs (abs_nonneg _)
      (mul_nonneg ((abs_nonneg _).trans hu) hz)
  intro k _ hk
  by_cases hk' : k.val = 0
  · simp only [Recovery.Letter.Restart.Mask.weight,hk',ite_true,zero_mul,sub_self]
  have hn : (⟨k.val,Finset.mem_erase.mpr ⟨hk',k.property⟩⟩ : ↥((box m).erase 0)) ≠ i :=
    fun he => hk (Subtype.ext (congrArg (fun z : ↥((box m).erase 0) => z.val) he))
  simp only [pad,dite_eq_right hk',hxy _ hn,sub_self]

variable [MeasurableSpace A] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d t Δ : ℝ} (h : Tag.Fits ν ε f R e d)
    (ψ : RealTest) (freq : ℝ) (g : J → RealTest)

include h in
theorem influence_bound (ht : 0 < t) (ht₁ : t ≤ 1) (Δ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m,
      Influence (channel ψ f R e freq g m ((width m:ℝ)^Δ) t) (Noise.height B Δ m) := by
  obtain ⟨W,hw⟩ := Stair.weights (Tag.menu ψ f) g
  obtain ⟨K,hK⟩ := h.channel_stable freq
  have hT := Normalize.stable J hK ht ht₁
  let B := K * ((1+t⁻¹) / t * Fintype.card (Tag.Slot (Piece.Row q r) J))
  have hb : 0 ≤ B := hT.nonneg
  refine ⟨B * (2 * |W|),by positivity,fun m i x y hxy => ?_⟩
  let a := Classical.choice (Tag.channel e R freq 0).nonempty
  let F := Draw.signals m (Tag.mark (A := A)) ((width m:ℝ)^Δ)
    (Recovery.Letter.Restart.Mask.coefficient m (Tag.menu ψ f) g) (Stair.color J Prod.snd)
  have he : Noise.height (B * (2 * |W|)) Δ m = B * (2 * Noise.height |W| Δ m) := by
    unfold Noise.height
    ring
  rw [he]
  let T := Normalize.table J t (Tag.channel e R freq)
  change Draw.variation (T (F (pad a x))) (T (F (pad a y))) ≤ _
  refine (hT.bound (F (pad a x)) (F (pad a y))).trans
    (mul_le_mul_of_nonneg_left ?_ hb)
  refine (pi_norm_le_iff_of_nonneg (by unfold Noise.height; positivity)).mpr fun s => ?_
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact reading (Δ := Δ) (W := |W|) (w := Stair.coefficient m (Tag.menu ψ f) g s) (fun k hk => (hw m s k hk).trans
    (div_le_div_of_nonneg_right (le_abs_self W) (by positivity))) _ a i x y hxy

include h in
theorem influence (ht : 0 < t) (ht₁ : t ≤ 1) (hΔ : Δ < 3/2) (D : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∃ κ : ℝ, 0 ≤ κ ∧ D * κ * (width m:ℝ)^(3/2:ℝ) ≤ 1 ∧
      Influence (channel ψ f R e freq g m ((width m:ℝ)^Δ) t) κ := by
  obtain ⟨B,hB,hb⟩ := influence_bound h ψ freq g ht ht₁ Δ
  have hl := (height_limit B (show Δ + 3/2 < 3 by linarith)).const_mul D
  rw [mul_zero] at hl
  filter_upwards [hl.eventually_le_const one_pos] with m hm
  refine ⟨_,by unfold Noise.height; positivity,?_,hb m⟩
  have hw : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos m)
  rw [Noise.height,Real.rpow_add hw] at hm
  simpa only [Noise.height,mul_assoc] using hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit
end
