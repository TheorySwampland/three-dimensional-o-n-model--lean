module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Slide the right curvature with a fixed probe. The two mutual
information terms for each finite test are monotone, including
when the background half-plane is unbounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Biarc Wing Filter MeasureTheory
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {X : H} {M : Set ℂ → VonNeumannAlgebra H}
    {f : Frame} {a b c R d C : ℝ}

local notation "𝓜" => planeNet G.net

def reading (X : H) (M : Set ℂ → VonNeumannAlgebra H) (f : Frame) (R a c d s : ℝ) :=
  chargeAt X (M (region f R a c (max a s))) (M (region f R a c (max a (s+d)))) (M (probe f R))

theorem reading_measurable [TopologicalSpace.SeparableSpace H]
    (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (v : Vacuum X)
    (hf : -(3/4:ℝ) ≤ f.base 0) (hR : R ≤ 1/100) (a c : ℝ) (hd : 0 ≤ d) :
    Measurable (reading X 𝓜 f R a c d) := by
  let P := fun s => region f R a c (max a s)
  have hi : Monotone P := fun _ _ h => region_mono f R a c (max_le_max le_rfl h)
  have ha (s : ℝ) : Apart (𝓜 (P s)) (𝓜 (probe f R)) :=
    m.planar.locality (region_disjoint (le_max_left ..))
  have hb := f.disk_bounded hf hR
  obtain ⟨S,hS⟩ := m.planar.matrix _ (probe_open f R) (hb.subset inter_subset_left)
  have hm (n : ℕ) : Measurable fun s => change X (S n) (𝓜 (P s)) (𝓜 (P (s+d))) := by
    have hh : Monotone fun s => mutualInfo X (S n) (𝓜 (P s)) :=
      fun _ t h => (hS.factor n).mutual_mono v.unit (m.planar.isotone (hi h))
        ((ha t).symm.mono (hS.subset n) le_rfl)
    exact ((hh.measurable.comp (measurable_id.add measurable_const)).sub hh.measurable).ennreal_ofReal
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro s
  have h₁ : P s ⊆ P (s+d) := hi (le_add_of_nonneg_right hd)
  have h₂ : P (s+d) \ closure (P s) ⊆ f.disk R := fun _ hz =>
    (region_diff hz.1 (fun h => hz.2 (subset_closure h))).1
  have ho (t : ℝ) : IsOpen (P t) := region_open _ _ _ _ _
  have hx := m.planar.matrix _ ((ho (s+d)).sdiff isClosed_closure) (hb.subset h₂)
  have hp := m.planar.locality (show Disjoint (P s) (P (s+d) \ closure (P s)) from
    disjoint_left.mpr fun _ h h' => h'.2 (subset_closure h))
  have hh := FiniteChain.arm_tendsto v.finite v.unit hx hS hp (ha s)
    ((ha (s+d)).mono (m.planar.isotone sdiff_subset) le_rfl)
  rw [← gain_join m (ho s) (ho (s+d)) h₁ (region_rim m hr _ _ _ _ _)] at hh
  exact hh

theorem reading_price [TopologicalSpace.SeparableSpace H]
    (m : Seamless M) (v : Vacuum X) (hf : -(3/4:ℝ) ≤ f.base 0) (hR : R ≤ 1/100)
    (hp : (a,b) ∈ sample) (hd : d ∈ Ioc (0:ℝ) (1/8)) (_hc : 0 ≤ C)
    (he : gain X M f R a b c ≤ ENNReal.ofReal C) :
    (∫⁻ s in Icc (-3:ℝ) (-(3/2)), reading X M f R a c d s) ≤ ENNReal.ofReal (14*d*C) := by
  have ha : a ∈ Icc (-5:ℝ) (-4) := hp.1
  have hb : b ∈ Icc (-1:ℝ) (-(1/2)) := hp.2
  let P := fun s => M (region f R a c s)
  have hm : Monotone P := fun _ _ h => m.planar.isotone (region_mono f R a c h)
  have hz := m.planar.locality (region_disjoint (f := f) (R := R) (c := c)
    (show a ≤ -(3/2)+(1/4) by linarith only [ha.2]))
  have hy := m.planar.matrix _ (probe_open f R) ((f.disk_bounded hf hR).subset inter_subset_left)
  have hs : d ∈ Ioc (0:ℝ) ((1/4)/2) := ⟨hd.1,by linarith only [hd.2]⟩
  have hu := slide (P := P) (a := -3) (b := -(3/2))
    (f := reading X M f R a c d) v hs (hm.monotoneOn _) hz hy
  refine (hu ?_).trans ?_
  · intro s h
    rw [reading,max_eq_right (by linarith only [ha.2,h.1] : a ≤ s),
      max_eq_right (by linarith only [ha.2,h.1,hd.1] : a ≤ s+d)]
  have hh := chargeAt_le_of_interval v.unit
    (hm (show a ≤ -3-1/4 by linarith only [ha.2]))
    (hm (show -(3/2)+1/4 ≤ b by linarith only [hb.1]))
    (m.planar.locality (region_disjoint (by linarith only [ha.2] : a ≤ -3-1/4)))
    (m.planar.locality (region_disjoint (by linarith only [ha.2,hb.1] : a ≤ b)))
  have hx := hd.1
  rw [Real.volume_Icc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hh.trans he) bot_le)
    bot_le).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
