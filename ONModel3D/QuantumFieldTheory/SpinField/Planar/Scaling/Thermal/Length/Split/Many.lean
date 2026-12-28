module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Puncture

/-! Many ordinary endpoints at a single inner charge record. If the
successful sites were sparse, both ends of a new marked pair could
avoid them, contradicting the three-end exchange. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split

open StatisticalMechanics.PhaseDiagram NonGaussian Bridge NearLeg
open Collision.Fusion (A B)
open Return (Active)
open Ratio.Mark

variable {C c D : ℝ}

theorem many (hC : 1 ≤ C) (hc : 0 < c) (hd : Density D c) :
    ∃ δ a : ℝ, 0 < δ ∧ 0 < a ∧ ∃ N : ℕ, ∀ (β : Band) (i : ℕ),
      N ≤ i → (2:ℝ)^i * m β ≤ D →
      let ν := XY.freeState (β:ℝ)
      Charge.Regular (B ν) (-slope) C (2^i) →
      ∀ x : Site, ∃ E ⊆ box (8*2^i), δ * (↑(2^i:ℕ):ℝ)^3 ≤ (E.card:ℝ) ∧
        ∀ w ∈ E, (↑(2^i:ℕ):ℝ) ≤ ‖w‖ ∧ a * B ν (2^i) * twoPoint ν x ≤ fourPoint ν 0 0 w x := by
  obtain ⟨δ,b,hδ,hb,N,h⟩ := puncture hC hc hd
  have hf := factor_pos
  let a := b/(2*factor)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨δ,a,hδ,ha,N,?_⟩
  intro β i hi hm ν hr x
  have hν : Active ν := Active.band β
  have hG := hν.twoPoint_pos x
  have hB := hν.amplitude_pos (2^i)
  let L := a * B ν (2^i) * twoPoint ν x
  have hL : 0 < L := mul_pos (mul_pos ha hB) hG
  let E := (box (8*2^i)).filter (fun w => (↑(2^i:ℕ):ℝ) ≤ ‖w‖ ∧ L ≤ fourPoint ν 0 0 w x)
  refine ⟨E,Finset.filter_subset ..,?_,fun w hw => (Finset.mem_filter.mp hw).2⟩
  by_contra! he
  obtain ⟨u,v,hu,hv,hl⟩ := h β i hi hm hr E he
  have ht (p q : Site) (hp : Outside (2^i) E p) (hq : Outside (2^i) E q) :
      fourPoint ν 0 0 p x * twoPoint ν q < L * (factor * A ν (2^i)) := by
    have hn : fourPoint ν 0 0 p x < L :=
      lt_of_not_ge fun hn => hp.2.2 (Finset.mem_filter.mpr ⟨hp.1,hp.2.1,hn⟩)
    have hh : twoPoint ν q ≤ factor * A ν (2^i) := by
      simpa only [sub_zero] using short_leg hν (by positivity : 0 < (2:ℕ)^i)
        (x := q) (u := 0) (by rw [dist_zero_right]; exact hq.2.1)
    exact (mul_lt_mul_of_pos_right hn (hν.twoPoint_pos q)).trans_le
      (mul_le_mul_of_nonneg_left hh hL.le)
  have hs := ((mul_le_mul_of_nonneg_right hl hG.le).trans
    (Return.Label.origin_triangle hν u v x)).trans_lt (add_lt_add (ht u v hu hv) (ht v u hv hu))
  have heq : b * (A ν (2^i) * B ν (2^i)) * twoPoint ν x = 2 * (L * (factor * A ν (2^i))) := by
    unfold L a
    field_simp
  rw [← two_mul, ← heq] at hs
  exact hs.false

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split
