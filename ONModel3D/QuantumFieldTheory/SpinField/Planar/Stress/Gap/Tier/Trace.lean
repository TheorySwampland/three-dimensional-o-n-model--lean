module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Slice

/-! # The normal entry for a general real primary

The sum of the entries for `A` and `Cₐ A` is even for integral spin.
Each summand decreases, so constancy of the sum suffices without
assuming that `A` is already an eigenvector of the reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

variable {a : Space} {q : ℝ} {g k : Space → ℝ}

theorem Regular.add (hg : Regular q g) (hk : Regular q k) : Regular q (g + k) := by
  obtain ⟨B,hB,hb⟩ := hg.bound
  obtain ⟨C,hC,hc⟩ := hk.bound
  refine ⟨fun x hx => (hg.diff _ hx).add (hk.diff _ hx), B+C, by positivity, ?_⟩
  intro x hx
  rw [fderiv_add (hg.diff _ hx) (hk.diff _ hx), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb _ hx) (hc _ hx))

theorem Slice.pair_constant (hg : Slice q a g) (hk : Slice q a k)
    (he : ∀ x, k x = g (-x)) (hd : Regular q g) (hd' : Regular q k)
    (hq : q < 1/2) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    g (t • a) = g (s • a) := by
  have hsum (x : Space) : (g+k) (-x) = (g+k) x := by
    simp only [Pi.add_apply,he,neg_neg,add_comm]
  have hc := (hg.add hk).axis_constant hsum (hd.add hd') hq ht hs
  simp only [Pi.add_apply] at hc
  rcases le_total t s with h|h
  · exact le_antisymm (by linarith [hk.axis_antitone ht hs h]) (hg.axis_antitone ht hs h)
  · exact le_antisymm (hg.axis_antitone hs ht h) (by linarith [hk.axis_antitone hs ht h])

variable {W : Type} [AddCommGroup W] [Module ℝ W] {m : ℕ}

theorem Primary.axis_constant (p : Primary m q W) (hm : (-1:ℝ)^m = 1) (hq : q < 1/2)
    (ha : Normal a) (hd : ∀ A, Regular q (p.entry a A)) (A : W)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    p.entry a A (t • a) = p.entry a A (s • a) :=
  (p.entry_slice ha A).pair_constant (p.entry_slice ha (p.C a A))
    (fun x => by rw [p.entry_swap ha, hm, one_mul]) (hd _) (hd _) hq ht hs

theorem Primary.spin_two_axis (p : Primary 4 0 W) (i : Fin 3)
    (hd : ∀ A, Regular 0 (p.entry (basis i) A)) (A : W)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    p.F (t • basis i) A (p.C (basis i) A) = p.F (s • basis i) A (p.C (basis i) A) :=
  p.axis_constant (by norm_num) (by norm_num) (.coord i) hd A ht hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
