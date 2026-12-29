module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Ring.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Observation
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Truncate the lattice exterior first. Its error is bounded by
the information between the entire excluded disk and a farther
exterior. Only bounded sets enter the upper comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Filter Metric MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord.Algebra
open NonGaussian (betaChi)
open Plane (entropy)
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : ℕ → ℝ} {S : Finset Sweep.Site → ℝ}
    {A B C U V : Set ℂ} {b y : ℝ}

private theorem trim (hs : StripEntropy S b)
    (ha : Sweep.Window A) (hb : Sweep.Window B) (hc : Sweep.Window C)
    (hi : A ⊆ B) (hj : B ⊆ C) :
    exteriorCost S A B ≤ mutualCost S A (C \ B) + exteriorCost S B C := by
  have h := hs.exterior_nonneg (hb.sdiff ha) hc (sdiff_subset.trans hj)
  have he : C \ (B \ A) = A ∪ (C \ B) := by ext; grind
  rw [exteriorCost,he] at h
  unfold mutualCost exteriorCost
  linarith only [h]

private theorem bounded_upper (h : Curve.PairTransfer S N Ω M) (hN : ∀ n, 0 < N n)
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hf : Isolated.ExteriorFinite Ω M)
    (ha : Sweep.Window A) (hb : IsOpen B) (hb' : Sweep.Window B) (hc : Sweep.Window C)
    (hu : IsOpen U) (hu' : Bornology.IsBounded U) (hv : IsOpen V) (hv' : V.Nonempty)
    (hi : closure A ⊆ U) (hj : closure U ⊆ V) (hk : closure V ⊆ B)
    (hy : mutualInfo Ω (M U) (M V).commutant < y) :
    ∀ᶠ n in atTop, mutualCost S (magnify (N n) A) (magnify (N n) C \ magnify (N n) B) < y := by
  let X := thickening 1 (closure C) \ closure V
  have hx : IsOpen X := isOpen_thickening.sdiff isClosed_closure
  have hx' : Bornology.IsBounded X := hc.bounded.closure.thickening.subset sdiff_subset
  have hp : X ⊆ Vᶜ := fun _ hz hv => hz.2 (subset_closure hv)
  have hd := disjoint_compl_right.mono hj (closure_minimal hp hv.isClosed_compl)
  have hsub : closure (C \ B) ⊆ X := by
    intro z hz
    have h₀ : z ∈ Bᶜ := closure_minimal (show C \ B ⊆ Bᶜ from fun _ h => h.2)
      hb.isClosed_compl hz
    exact ⟨self_subset_thickening one_pos _ (closure_mono sdiff_subset hz),
      fun h => h₀ (hk h)⟩
  have hu₀ := hf U V hu hu' hv hv' hj
  have hm₀ : M X ≤ (M V).commutant := hm.locality (disjoint_compl_left.mono_left hp)
  have hh := h.upper ha (hc.sdiff hb') hu hu' hx hx' hi hsub hd y
    ((hu₀.mutual_mono hΩ hm₀).trans_lt hy)
  filter_upwards [hh] with n hn
  rwa [mean_eq S (hN n) ha (hc.sdiff hb'),scale_diff (hN n)] at hn

private theorem scale_ball {s : ℝ} (hs : 0 < s) (b : ℝ) :
    magnify s (ball 0 b) = ball 0 (s*b) := by
  change s • ball (0:ℂ) b = _
  rw [smul_ball hs.ne',smul_zero,Real.norm_eq_abs,abs_of_pos hs]

theorem exterior_upper {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (h : Curve.PairTransfer (entropy ν) N Ω M)
    (hN : ∀ n, 0 < N n) (ht : Tendsto N atTop atTop)
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hf : Isolated.ExteriorFinite Ω M)
    (ha : Sweep.Window A) (hb : 0 < b)
    (hu : IsOpen U) (hu' : Bornology.IsBounded U) (hv : IsOpen V) (hv' : V.Nonempty)
    (hi : closure A ⊆ U) (hj : closure U ⊆ V) (hk : closure V ⊆ ball 0 b)
    (hy : mutualInfo Ω (M U) (M V).commutant < y) :
    ∀ᶠ n in atTop,
      exteriorCost (entropy ν) (magnify (N n) A) (magnify (N n) (ball 0 b)) < y := by
  obtain ⟨z,hz,hz'⟩ := exists_between hy
  obtain ⟨m,hm',he⟩ := remote hν (sub_pos.mpr hz')
  have hh := bounded_upper (B := ball 0 b) h hN hΩ hm hf ha isOpen_ball (window_ball 0 b)
    (window_ball 0 (m*b)) hu hu' hv hv' hi hj hk hz
  have h₁ : A ⊆ ball (0:ℂ) b := subset_closure.trans
    (hi.trans (subset_closure.trans (hj.trans (subset_closure.trans hk))))
  have h₂ : ball (0:ℂ) b ⊆ ball 0 (m*b) := ball_subset_ball
    (le_mul_of_one_le_left hb.le hm'.le)
  filter_upwards [hh,(ht.atTop_mul_const hb).eventually he] with n hn hi
  have htrim := trim (Plane.strip hν) (ha.magnify (hN n))
    ((window_ball 0 b).magnify (hN n)) ((window_ball 0 (m*b)).magnify (hN n))
    (image_mono h₁) (image_mono h₂)
  have hx : exteriorCost (entropy ν) (magnify (N n) (ball 0 b)) (magnify (N n) (ball 0 (m*b))) ≤
      y-z := by
    rw [scale_ball (hN n),scale_ball (hN n),mul_left_comm (N n) m]
    exact hi
  exact htrim.trans_lt ((add_lt_add_of_lt_of_le hn hx).trans_eq (show z + (y-z) = y by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
