module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Window

/-! Fubini at the two moving radii. The bound on the arm is applied
only over the range of translations used by the larger radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {n : ℕ} {M w r t x D : ℝ}


open Leakage (edge labels ArmBound)
variable {L H A δ C B : ℝ} {k : ℕ}

theorem window (hs : StripEntropy S M) (hD : ∀ t, Tube.reading S t ∈ Icc 0 D)
    (hn : 2 ≤ n) (hnw : 1000 ≤ (n:ℝ)*w)
    (hL : log ((n:ℝ)*w*(1/12)) = L) (hH : log ((n:ℝ)*w*(1/16)) = H)
    (hl : 0 < L) (hh : 0 < H)
    {U : ℝ → ℝ → ℝ} {V : ℝ → ℝ} (hU : ∀ z s, 0 ≤ U z s) (hV : ∀ s, 0 ≤ V s)
    (h₁ : ∀ u, ∀ z ∈ Ioo 0 L, -flow S n (exp (u+L)) (u+z) ≤ U z (u+z))
    (h₂ : ∀ q s : ℝ, exp s < q → flow S n q s ≤ V s)
    (hi : IntegrableOn (fun p : ℝ × ℝ => U p.1 (t+p.1+p.2)) (Ioo 0 L ×ˢ Potential.band k))
    (hj : IntegrableOn (fun p : ℝ × ℝ => V (t+p.1+p.2)) (Ioo 0 H ×ˢ Potential.band k)) :
    n*w * (∫ s in Potential.band k, ∫ x in labels, edge S n w (t+s) x) ≤
      (∫ z in Ioo 0 L, ∫ s in Potential.band k, U z (t+z+s)) +
      (∫ z in Ioo 0 H, ∫ s in Potential.band k, V (t+z+s)) +
      volume.real (Potential.band k) * D := by
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hi hj
  have hn' : 0 < n := by omega
  have hw := pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 1000).trans_le hnw) (Nat.cast_nonneg _)
  have hd : IntegrableOn (fun _ => D) (Potential.band k) := integrableOn_const measure_Icc_lt_top.ne
  have hq := (hi.integral_prod_right.add hj.integral_prod_right).add hd
  have hu := (Leakage.integrable_edge hs hn' w t k).const_mul ((n:ℝ)*w)
  have hm := integral_mono_ae hu hq (by
    filter_upwards [hi.prod_left_ae,hj.prod_left_ae] with s hu' hv'
    have ha : IntegrableOn (fun z => U z ((t+s)+z)) (Ioo 0 L) := by
      simp only [add_right_comm t s]
      exact hu'
    have hb : IntegrableOn (fun z => V ((t+s)+z)) (Ioo 0 H) := by
      simp only [add_right_comm t s]
      exact hv'
    apply (endpoint hs hD hn hw hnw (Leakage.integrable_edge_label hs hn' w (t+s))).trans
    have hc := compare_label hs hn hnw hL hH hl hh hU hV (h₁ (t+s)) h₂ ha hb
    simp only [add_right_comm t s] at hc
    exact add_le_add_left hc D)
  rw [integral_const_mul,integral_add' (hi.integral_prod_right.add hj.integral_prod_right) hd,
    integral_add' hi.integral_prod_right hj.integral_prod_right,setIntegral_const,smul_eq_mul] at hm
  refine hm.trans_eq ?_
  rw [integral_integral_swap (f := fun s z => U z (t+z+s)) hi.swap,
    integral_integral_swap (f := fun s z => V (t+z+s)) hj.swap]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge
end
