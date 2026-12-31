module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Cost.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Actual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.Finite

/-! Select all constants and the horizontal threshold before
the source strength. At each source the two fixed-radius prices,
all horizontal band prices and the terminal price give Rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Cost

open Real Set Filter Biarc Wing
open Tip (Allow Rates Prices)
open Loop.Pressure (radius)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {F : ℝ → ℝ} {Δ : ℝ}

local notation "𝓜" => planeNet G.net

def Center (G : Ground H) :=
  ∀ q ∈ Ioc (0:ℝ) 1, ∃ w₀ w₁ L : ℝ, w₀ ∈ Ioc 0 q ∧ w₁ ∈ Ioc 0 q ∧ 0 < L ∧
    ∀ X : H, Vacuum X → ∀ᶠ h : ℝ in 𝓝[>] 0, Middle X (planeNet G.net) q w₀ w₁ L h

theorem prices [TopologicalSpace.SeparableSpace H]
    (m : Seamless 𝓜) (hc : Corner.Circles G) (hΩ : ‖G.vacuum‖ = 1)
    (hr : Corner.Rotations G ξ) (hv : ∀ T, Vacuum (ξ T)) (hΔ : Δ < 3)
    (ho : Wing.Collar.Enhanced G ξ F Δ) (hi : Bridge.Uniform G ξ F Δ)
    (ht : Terminal G ξ F Δ) (hj : Center G) : Prices G ξ F Δ := by
  obtain ⟨l,w,A,hl,hw,ha,ho⟩ := ho
  obtain ⟨r,C,hr',hC,hi⟩ := hi
  let u := min w (r/4)
  have hu := lt_min hw.1 (div_pos hr' (by norm_num : (0:ℝ) < 4))
  have hu' : u ≤ 1/10^4 := by
    unfold u
    linarith only [min_le_left w (r/4),hw.2]
  obtain ⟨q,hq,hq',hg⟩ := choose_radius hu
  obtain ⟨w₀,w₁,L,h₀,h₁,hL,hj⟩ := hj q hq
  let K := max (constant A C l) (2*L*fixed A C l L)
  refine ⟨1,K,q,(constant_nonneg ha.le hC.le hl.pos).trans (le_max_left ..),hq,?_⟩
  have hm := tendsto_rpow_atTop (show 0 < 1/(3-Δ) from one_div_pos.mpr (sub_pos.mpr hΔ))
  filter_upwards [ho exponent exponent_mem,hi exponent exponent_mem,ht,
    hm.eventually (eventually_ge_atTop 1)] with T hE hI hT hM
  let M := T^(1/(3-Δ))
  have hR : Readings G ξ T M l u A C := by
    refine ⟨m,hc,hΩ,hr,hv T,hM,hl,hu',ha.le,hC.le,fun v h => ?_,fun v h => ?_⟩
    · exact hE v ⟨h.1,h.2.trans (min_le_left ..)⟩
    exact hI (4*v) ⟨mul_pos (by norm_num) h.1,by
      linarith only [h.2.trans (show u ≤ r/4 from min_le_right ..)]⟩
  obtain ⟨D,hD⟩ := hT
  refine ⟨D,?_⟩
  filter_upwards [hj (ξ T) (hv T),hD,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with h hJ hh hp hh'
  have hsmall : h ∈ Icc (0:ℝ) 1 := ⟨(show 0 < h from hp).le,(show h < 1 from hh').le⟩
  refine ⟨hR.center hL ⟨h₀.1,h₀.2.trans hq'⟩ ⟨h₁.1,h₁.2.trans hq'⟩ (le_max_right ..) hJ,
    fun v h => ?_,hh⟩
  obtain ⟨hw',hs⟩ := hg v h
  have hs' : radius v ∈ Ioc (0:ℝ) (1/100) :=
    ⟨hw'.1,by linarith only [hw'.2,hu']⟩
  exact ⟨output A C M l v (radius v),arc hR.mass ha.le hC.le hl.pos h.1 hs' (le_max_left ..),
    hR.shell hsmall h.1 hw' hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Cost
end
