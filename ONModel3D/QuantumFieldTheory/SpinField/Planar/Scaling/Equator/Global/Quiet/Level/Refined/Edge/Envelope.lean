module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bracket the two actual open sets by the two painted graphs, leaving the rear wing unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open UniqueCFT.Geometry.Pulse (above)
open scoped ComplexConjugate Topology ENNReal
open Corner Corner.Thin
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (conjugate conjugate_mul)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {P Q Z : Set ℂ} {C c h : ℝ}

open UniqueCFT.Entropy.Pulse (planeNet_local planeNet_monotone)

def right (a b u : ℝ) := {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ |z.im| ≤ u * |z.re|}

variable {u a b : ℝ} {f : ℝ → ℝ} {n : ℕ} {S : Set ℝ}

theorem fixed_rear (ha : 0 < a) (hu : 0 < u)
    (d : Changes (above 0) (right a b u) (rear u) P Q Z) : Exterior P Z u := by
  refine ⟨hu,d.test,d.probe,d.apart.mono_left d.mono,?_⟩
  intro z hz hy
  have h : z ∉ right a b u ∪ rear u := fun h => h.elim
    (fun h => ha.not_ge (h.1.trans hz)) (fun h => hy.not_ge h.2)
  exact ⟨fun hp => Classical.byContradiction fun hn => h (d.extra ⟨d.mono hp,hn⟩),
    fun hp => Classical.byContradiction fun hn => h (d.fixed ⟨hp,hn⟩)⟩

theorem bracket (ha : 0 < a) (hu : 0 < u)
    (d : Changes (above 0) (right a b u) (rear u) P Q Z)
    (hf : Stair a (2*u) f) (hs : Icc a b ⊆ S) :
    front P (paint f S) ⊆ P ∧ Q ⊆ front P (-paint f S) := by
  have hp := (hf.loss hu S).1
  have hq {z : ℂ} (hz : z ∈ right a b u) : u*|z.re| < paint f S z.re := by
    rw [paint,indicator_of_mem (hs ⟨hz.1,hz.2.1⟩)]
    exact lt_of_lt_of_le (by linarith only [mul_pos hu (abs_pos.mpr (ha.trans_le hz.1).ne')])
      (hf.between z.re).1
  constructor
  · intro z hz
    rcases (show z ∈ raw P (paint f S) from interior_subset hz) with hh|⟨hr,hh⟩
    · exact hh.2
    by_contra hn
    rcases d.fixed ⟨(hp z.re).trans_lt hh,hn⟩ with h|h
    · exact (hh.trans_le (le_abs_self z.im)).not_ge (h.2.2.trans (hq h).le)
    exact hr.not_ge h.1
  refine interior_maximal ?_ d.second
  intro z hz
  rcases le_or_gt z.re 0 with hr|hr
  · refine Or.inl ⟨hr,?_⟩
    by_contra hn
    exact ha.not_ge ((d.change ⟨hz,hn⟩).1.trans hr)
  refine Or.inr ⟨hr,?_⟩
  rw [Pi.neg_apply]
  by_cases he : 0 < z.im
  · exact lt_of_le_of_lt (neg_nonpos.mpr (hp _)) he
  rcases d.extra ⟨hz,he⟩ with h|h
  · linarith only [(abs_le.mp h.2.2).1,hq h]
  exact (hr.not_ge h.1).elim

theorem slab (N : Network G) (ha : 0 < a) (hu : 0 < u) (ht : Local G (8*u) h)
    (hN : b ≤ 2 * span a n) (d : Changes (above 0) (right a b u) (rear u) P Q Z) :
    fare G P Q Z ≤ ((2*(n+1) + 2*n):ℝ≥0∞) * ENNReal.ofReal (rate h) := by
  obtain ⟨f,hf⟩ := staircase ha (by positivity : 0 < 2*u)
  have hs : Icc a b ⊆ filled a (n+1) n :=
    (Icc_subset_Icc_right hN).trans (all_filled ha)
  have hd := fixed_rear ha hu d
  have hb := bracket ha hu d hf hs
  refine le_trans ?_ (toll_filled N hd hf ht ha le_rfl)
  exact chargeAt_le_of_interval N.unit (planeNet_monotone _ hb.1)
    (planeNet_monotone _ hb.2) (planeNet_local _ G.locality (d.apart.mono_left d.mono))
    (planeNet_local _ G.locality (hd.separate _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
