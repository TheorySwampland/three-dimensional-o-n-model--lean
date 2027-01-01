module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Factor

/-! In the triangular recurrence the input at the current degree uses the same
box as its output. Only the strict lower degrees need the smaller box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Finset Reference Real
open Reverse (Test normAt lift normAt_mono normAt_lift normAt_nonneg)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {n m N r R k j a P : ℕ} {p q : Letters A}
    {B C D E H c : ℝ} {f g : Test A N}

variable {d t : ℕ} {hn : n ≤ m} {hm : m ≤ N}
    {u : ℕ → Letters A} {G : ℕ → ℕ → Test A N} {W : ℕ → ℕ → Rule A}

set_option maxHeartbeats 800000 in
theorem column
    (hH : 0 ≤ H) (hB : 1 ≤ B) (hE : 0 ≤ E) (hr : 0 < r) (ht : t ≤ N)
    (h₀ : Approx (u 0) hm (2*r) r H 0 (G 0 d))
    (hG : ∀ i < t, G (i+1) d = ∑ j ∈ range (d+1), W i (d-j) N N ⟨le_rfl⟩ (G i j))
    (h0 : ∀ i < t, Move (W i 0) (u i) (u (i+1)) (le_refl m) hm (2*r) r (2*r) r 1 (B*E))
    (hp : ∀ i < t, ∀ j < d, Move (W i (d-j)) (u i) (u (i+1)) hn hm R R (2*r) r B (B*E))
    (hl : ∀ i < t, ∀ j < d, Approx (u i) (hn.trans hm) R R H (E*H) (G i j)) :
    Approx (u t) hm (2*r) r (factor N d B*H) (E*(factor N d B*H)) (G t d) := by
  have hb := zero_le_one.trans hB
  refine advance (u := u) (d := d) (hn := hm) (F := fun i => G i d) hH hB hE h₀ ?_ ht
  intro i hi X Y h
  have hz := (h0 i hi).apply hr zero_le_one (mul_nonneg hb hE) h
  rw [one_mul,one_mul] at hz
  have hsum := Approx.sum (p := u (i+1)) (hn := hm) (R := 2*r) (r := r) (s := range d)
    (F := fun j => W i (d-j) N N ⟨le_rfl⟩ (G i j))
    (fun j hj => (hp i hi j (mem_range.mp hj)).apply hr hb (mul_nonneg hb hE)
      (hl i hi j (mem_range.mp hj))) (by omega) hr
  rw [card_range] at hsum
  rw [hG i hi,sum_range_succ,tsub_self,add_comm _ (W i 0 N N ⟨le_rfl⟩ (G i d))]
  exact hz.add hsum (by omega) hr

theorem Move.mono {U : Rule A} (h : Move U p q hn hm R r k j B C)
    {B' C' : ℝ} (hB : B ≤ B') (hC : C ≤ C') : Move U p q hn hm R r k j B' C' :=
  ⟨h.linear,fun f => (h.inside f).trans (mul_le_mul_of_nonneg_right hB (normAt_nonneg ..)),
    fun f => (h.outside f).trans (mul_le_mul_of_nonneg_right hB (normAt_nonneg ..)),
    fun f => (h.tail f).trans (mul_le_mul_of_nonneg_right hC (normAt_nonneg ..))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
