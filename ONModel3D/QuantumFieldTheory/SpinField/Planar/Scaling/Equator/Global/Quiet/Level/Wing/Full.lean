module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Advance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two infinite terminal sums start at any common cutoff.
Adding the central readout yields a pointwise majorant for the full
two-circle chamber increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing

open Real Metric Set Biarc Loop.Time
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {ξ : ℝ → H}
    {T C w l t u x : ℝ} {v : ℕ → ℝ}
    {f k j : Frame} {p : ℝ × ℝ}

local notation "𝓜" => planeNet G.net

def cost (v : ℕ → ℝ) := ∑' n, ENNReal.ofReal (9*v n)

namespace Journey

variable (h : Journey f p w l) (s : Setting G ξ T C)
include h s

theorem tails
    (hk : Arm f k p.1 (pair w l p).1 w (-1) (old f p w) (fresh f p w l))
    (hj : Arm f j p.2 (pair w l p).2 w 1 (old f p w) (fresh f p w l))
    (hx : x ∈ Ico (start w) 0)
    (hr : ∀ n, Receipt (ξ T) 𝓜 p (pair w l p) t (scale x n) C (v n)) :
    chargeAt (ξ T) (𝓜 (stage k j x x (old f p w) (fresh f p w l))) (𝓜 (fresh f p w l))
      (𝓜 (f.disk w)).commutant ≤ cost v + cost v := by
  obtain ⟨_,_,⟨q⟩⟩ := s.source
  have hj' : Arm f j p.2 (pair w l p).2 w (-(-1)) (old f p w) (fresh f p w l) := by
    rw [neg_neg]
    exact hj
  have hy : start w ≤ 0 := hx.1.trans hx.2.le
  have ha : Apart (𝓜 (fresh f p w l)) (𝓜 (f.disk w)).commutant := by
    rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact q.planar.isotone inter_subset_left
  refine (chargeAt_subadditive s.vacuum.unit ha
    (q.planar.isotone (stage_mono k j x (old f p w) (fresh f p w l) hx.2.le))
    (q.planar.isotone (stage_subset h.mono))).trans (add_le_add ?_ ?_)
  · exact hk.price s (h.sweep s) hj'.frame hx hx.1 (v := v) (t := t)
      fun n => ⟨(hr n).scale,(hr n).left,(hr n).left'⟩
  have hh := hj.price s (h.sweep s) hk.frame hx hy (v := v) (t := t)
    fun n => ⟨(hr n).scale,(hr n).right,(hr n).right'⟩
  rw [stage_swap j k x 0,hj.finished hk h.mono] at hh
  exact hh

theorem split (hx : x ∈ Ico (start w) 0)
    (hk : Arm f k p.1 (pair w l p).1 w (-1) (old f p w) (fresh f p w l))
    (hj : Arm f j p.2 (pair w l p).2 w 1 (old f p w) (fresh f p w l))
    (hr : ∀ n, Receipt (ξ T) 𝓜 p (pair w l p) t (scale x n) C (v n)) :
    f.full (ξ T) 𝓜 p w l ≤
      chargeAt (ξ T) (𝓜 (old f p w)) (𝓜 (stage k j x x (old f p w) (fresh f p w l)))
        (𝓜 (f.disk w)).commutant + (cost v + cost v) := by
  obtain ⟨_,_,⟨q⟩⟩ := s.source
  have ha : Apart (𝓜 (fresh f p w l)) (𝓜 (f.disk w)).commutant := by
    rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact q.planar.isotone inter_subset_left
  have hi : old f p w ⊆ stage k j x x (old f p w) (fresh f p w l) := subset_union_left
  exact (chargeAt_subadditive s.vacuum.unit ha (q.planar.isotone hi)
    (q.planar.isotone (stage_subset h.mono))).trans (add_le_add le_rfl (h.tails s hk hj hx hr))

theorem full (hc : Receipt (ξ T) 𝓜 p (pair w l p) t (w/3) C u)
    (hr : ∀ n, Receipt (ξ T) 𝓜 p (pair w l p) t (scale (start w) n) C (v n)) :
    f.full (ξ T) 𝓜 p w l ≤ ENNReal.ofReal (9*u) + (cost v + cost v) := by
  obtain ⟨k,j,hk,hj⟩ := h.ends
  exact (h.split s (start_mem h.size.1) hk hj hr).trans
    (add_le_add (h.central s hk.frame hj.frame hc) le_rfl)

end Journey

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing
end
