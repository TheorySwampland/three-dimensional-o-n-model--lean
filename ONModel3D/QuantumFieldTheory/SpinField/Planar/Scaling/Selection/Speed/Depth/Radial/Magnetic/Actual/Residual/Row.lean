module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Contrast
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The clipped row is small on every panel. At the cost of a
higher spatial degree it has arbitrary precision on bounded tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Filter Finset Reference Meet
open Chain.Scale.Report (gap distance strong)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Real (exp log)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {a w : ℕ → ℝ} {m b k : ℕ} {K : Channel b A} {v : Letters A}
    {p q : ℕ → ℤ → Letters A} {D : Detector A X} {κ r L : ℝ}

open Meet.Reading (positive cubes)
open Chain.Scale.Report (moment_le distance_nonneg)
open Update.Clip (Contrast)

variable [TopologicalSpace A] [DiscreteTopology A] [Nonempty A] [BorelSpace A]

theorem tower_bound {P Q : Letters A} (hQ : ∀ S x, 0 < entries Q S x)
    {t : ℕ} (hk : 0 < k) {E : ℝ} (h : Chain.Scale.Report.distance k t P Q ≤ E) (n : ℕ) :
    (((Test.sample Q hQ).tower P cubes).law (n+1)).moment k ≤ ((1+(n:ℝ))^t*E)^k := by
  refine (moment_le hk t P Q n).trans ?_
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) (distance_nonneg _ _ _ _))
    (mul_le_mul_of_nonneg_left h (by positivity)) _

theorem cost (h : Linked l w m K v κ D p q) (hL : 0 < L) :
    ∃ t : ℕ, ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ L*window (size D p q w m) s →
      ∀ S : ℕ, Reverse.Cost (q s i) 2 t (size D p q w m s^((1:ℝ)/4))
        (Ray.clipped (p s i) (q s i) (positive (h.source.floor s i) h.lower) S) := by
  obtain ⟨t,ht⟩ := distances h (le_rfl : 2 ≤ 2)
  refine ⟨t+1,?_⟩
  filter_upwards [ht L hL (1/2) (by norm_num),h.positive.pos,
    absorb h.positive (show (1:ℝ)/4 < 1/2 by norm_num) 6] with s hs hp hc i hi S
  have hq := positive (h.source.floor s i) h.lower
  have h₀ := Reverse.correction_cost (Test.sample (q s i) hq)
    (Test.control hq (p s i) (fun _ => 0)) (Real.rpow_nonneg hp.le _)
    (tower_bound hq two_pos (hs i hi)) S
  exact h₀.mono (by positivity) le_rfl le_rfl hc

theorem contrast (h : Linked l w m K v κ D p q) (hL : 0 < L) (r : ℝ) :
    ∃ t : ℕ, ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ L*window (size D p q w m) s →
      Contrast (positive (h.target.floor s i) h.lower) (positive (h.source.floor s i) h.lower)
        t (size D p q w m s^r) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*r)
  let k := n+2
  have hk : 2 ≤ k := by unfold k; omega
  have hr : r < (1:ℝ)/2*k := by unfold k; push_cast; linarith only [hn]
  obtain ⟨t,ht⟩ := distances h hk
  obtain ⟨j,hj⟩ := distances h (le_rfl : 2 ≤ 2)
  refine ⟨max (j+1) (t*k+1),?_⟩
  filter_upwards [ht L hL (1/2) (by norm_num),hj L hL 0 zero_lt_one,h.positive.pos,
    absorb h.positive hr (4*3^k)] with s hs hj hp hb i hi
  have h₂ := hj i hi
  rw [Real.rpow_zero] at h₂
  have hq := positive (h.source.floor s i) h.lower
  refine ⟨⟨j,le_max_left _ _,tower_bound hq two_pos h₂⟩,
    ⟨k,t,_,Real.rpow_nonneg hp.le _,le_max_right _ _,?_,tower_bound hq (by omega) (hs i hi)⟩⟩
  rw [← Real.rpow_mul_natCast hp.le]
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end
