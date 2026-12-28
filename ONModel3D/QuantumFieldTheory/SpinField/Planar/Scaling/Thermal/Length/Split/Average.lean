module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Column

/-! The density at the inner scale absorbs one ordinary column sum.
At least half the initial volume then has small individual cost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split

open StatisticalMechanics PhaseDiagram NonGaussian Bridge
open Collision.Fusion (A B)
open Return (Active)

variable {K G W T a c D L δ V : ℝ} {S : Finset Site} {x y u : Site}

theorem average (hc : 0 < c) (hd : Density D c) (ha : 0 < a)
    (hK : 0 < K) (hT : 0 < T) (hG : 0 < G) (hW : 0 < W)
    (β : Band) (i : ℕ) (hm : (2:ℝ)^i * m β ≤ D)
    (hu : Remote (XY.freeState β) x K G u)
    (hdiag : fourPoint (XY.freeState β) x y u u ≤ T * G * W)
    (hS : S ⊆ move u (box (8*2^i)))
    (hrem : ∀ w ∈ S, Remote (XY.freeState β) x K G w)
    (h : ∀ w ∈ S, (↑(2^i:ℕ):ℝ) ≤ ‖w-u‖ ∧
      a * B (XY.freeState β) (2^i) * twoPoint (XY.freeState β) (x-u) ≤
        fourPoint (XY.freeState β) u u w x) :
    (∑ w ∈ S, fourPoint (XY.freeState β) x y u w * relative β i) ≤
      columnCost K * T / (a*c) * (↑(2^i:ℕ):ℝ)^3 * G * W := by
  have hν := Active.band β
  have hsum := window_sum hν (by positivity) hK hT hG hW ha hu hdiag hS hrem h
  have hden : c * A (XY.freeState β) (2^i) ≤ g β i :=
    hd β β.property _ (one_le_pow₀ one_le_two) (by simpa only [Nat.cast_pow,Nat.cast_two] using hm)
  have hg : 0 < g β i := hν.axial_pos _
  have hq : relative β i = B (XY.freeState β) (2^i) / g β i := rfl
  have hP := columnCost_pos K
  rw [← Finset.sum_mul,hq]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hsum hc.le,
    mul_le_mul_of_nonneg_left hden (show 0 ≤ columnCost K * T * (↑(2^i:ℕ):ℝ)^3 * G * W by positivity)]

theorem small {f : Site → ℝ} (hδ : 0 < δ) (hL : 0 < L) (hG : 0 < G) (hW : 0 < W)
    (hf : ∀ w, 0 ≤ f w) (hv : δ * V ≤ (S.card:ℝ))
    (hs : (∑ w ∈ S, f w) ≤ L * V * G * W) :
    ∃ E ⊆ S, δ/2 * V ≤ (E.card:ℝ) ∧ ∀ w ∈ E, f w ≤ 2*L/δ * G * W := by
  let t := 2*L/δ * G * W
  have ht : 0 < t := by unfold t; positivity
  let E := S.filter fun w => f w ≤ t
  refine ⟨E,Finset.filter_subset ..,?_,fun w hw => (Finset.mem_filter.mp hw).2⟩
  have hu : ((S \ E).card:ℝ) ≤ δ/2 * V := by
    apply le_of_mul_le_mul_right _ ht
    have hc (w) (hw : w ∈ S \ E) : t ≤ f w := by
      obtain ⟨hw',hn⟩ := Finset.mem_sdiff.mp hw
      exact (lt_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨hw',h⟩)).le
    calc
      _ = ∑ _ ∈ S \ E, t := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ w ∈ S \ E, f w := Finset.sum_le_sum hc
      _ ≤ ∑ w ∈ S, f w := Finset.sum_le_sum_of_subset_of_nonneg
        Finset.sdiff_subset (fun w _ _ => hf w)
      _ ≤ L * V * G * W := hs
      _ = _ := by unfold t; field_simp
  have he : (S.card:ℝ) ≤ ((S \ E).card:ℝ) + E.card := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card
  linarith only [hu,hv,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split
