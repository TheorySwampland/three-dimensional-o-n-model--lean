module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Collision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The same intermediate spacing works on both charts.
At the standard dyadic scale the total number of obstructions is
quadratic in its reciprocal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Set Filter
open Refined.Cell (envelope)
open Refined.Dyadic (step Spaced)
open scoped Classical Topology

variable {V V' : Set ℂ} {φ φ' : ℂ → ℂ} {F F' : Pencil} {s a a' b R u t : ℝ}
    {K K' : Finset (ℂ × ℝ)}

def list (K : Finset (ℂ × ℝ)) (F : Pencil) (a b : ℝ) := source K a ∪ drawnAt F b

structure Scale (K : Finset (ℂ × ℝ)) (F : Pencil) (a b s R : ℝ) : Prop where
  pos : 0 < s
  small : 100*s ≤ 1
  first : a ∈ Icc s (2*s)
  second : b ∈ Icc s (2*s)
  separated : Catalog s R (list K F a b)

theorem ready (g : Ruler V φ F) (hs : 0 < s) (hu : 100*s ≤ 1)
    (ha : a ∈ Icc s (2*s)) (hb : b ∈ Icc s (2*s)) (hk : Spaced K a)
    (hR : 24 ≤ R) (hr : ∀ i ∈ K, ‖i.1‖ ≤ R ∧ i.2 ≤ R)
    (h : ∀ i, ¬hit K F s a i b) : Scale K F a b s R :=
  ⟨hs,hu,ha,hb,(source_catalog hs ha.1 (by linarith only [hu,ha.2]) hk
    (by linarith only [hR]) hr).joined (g.catalog hs (by linarith only [hu]) hb.1 hR)
    (no_hit hs ha.1 hb.1 h)⟩

theorem offset (g : Ruler V φ F) (g' : Ruler V' φ' F')
    (hR : 24 ≤ R) (hr : ∀ i ∈ K, ‖i.1‖ ≤ R ∧ i.2 ≤ R)
    (hr' : ∀ i ∈ K', ‖i.1‖ ≤ R ∧ i.2 ≤ R) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ a ∈ Icc s (2*s), ∀ a' ∈ Icc s (2*s),
      Spaced K a → Spaced K' a' →
        ∃ b, Scale K F a b s R ∧ Scale K' F' a' b s R := by
  let C : ℝ := (K.card+39:ℝ)*39 + (K'.card+39:ℝ)*39
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1/100 by norm_num)),mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < (1/5)/C by positivity))] with s hs hu hl a ha a' ha' hk hk'
  change 0 < s at hs
  change s < 1/100 at hu
  have hu' : s ≤ 1 := by linarith only [hu]
  have hh : (Fintype.card (Test s K ⊕ Test s K'):ℝ)*s^3 ≤ 1/5 := by
    rw [Fintype.card_sum,Nat.cast_add,pow_succ,← mul_assoc,add_mul]
    exact (mul_le_mul_of_nonneg_right (add_le_add (count hs hu' K) (count hs hu' K')) hs.le).trans
      ((mul_comm C s).trans_le ((lt_div_iff₀ hc).mp hl).le)
  let P : Test s K ⊕ Test s K' → ℝ → Prop := Sum.elim (hit K F s a) (hit K' F' s a')
  obtain ⟨b,hb,h⟩ := dodge (P := P) hs hh (by
    rintro (i|i)
    · exact hit_width g K s a i
    exact hit_width g' K' s a' i)
  have hm : 100*s ≤ 1 := by linarith only [hu]
  exact ⟨b,ready g hs hm ha hb hk hR hr (fun i => h (.inl i)),
    ready g' hs hm ha' hb hk' hR hr' (fun i => h (.inr i))⟩

theorem normalized (ht : t ∈ Ioo (1:ℝ) 2) (n : ℕ) :
    step t n ∈ Icc (step 1 n) (2*step 1 n) := by
  simp only [step,mem_Icc,← mul_div_assoc,mul_one]
  exact ⟨div_le_div_of_nonneg_right ht.1.le (by positivity),
    div_le_div_of_nonneg_right ht.2.le (by positivity)⟩

theorem spaced (h : ∀ᶠ n in atTop, Spaced K (step t (n+1))) :
    ∀ᶠ n in atTop, Spaced K (step t n) := by
  obtain ⟨j,hj⟩ := eventually_atTop.1 h
  exact eventually_atTop.2 ⟨j+1,fun n hn => by
    rw [← Nat.sub_add_cancel (show 1 ≤ n by omega)]
    exact hj _ (by omega)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
end
