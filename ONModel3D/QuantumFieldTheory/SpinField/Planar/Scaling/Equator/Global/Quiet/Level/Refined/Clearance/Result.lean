module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Clearance.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Uniform aperture for a fixed number of supports. The full
dependence on the mesh width of the marked patches is s^12. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clearance

open Set Metric Transverse
open scoped ComplexConjugate Topology Classical

variable {p q c x y z u v : ℂ} {r s t d ρ ε a K R : ℝ}

variable {i j : ℂ × ℝ} {L : Finset (ℂ × ℝ)} {n : ℕ}

open Read.Cut (Chart)
open Filter

theorem eventually_fine (n : ℕ) (hR : 1 ≤ R) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Fine s (width n) R := by
  have hw := width_pos n
  have h₁ : Continuous (fun s : ℝ => 8*s^8) := by fun_prop
  have h₂ : Continuous (fun s : ℝ => 4*s^11) := by fun_prop
  have h₃ : Continuous (fun s : ℝ => 128*R^2*s^6) := by fun_prop
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1/10000 by norm_num)),
    h₁.continuousWithinAt.tendsto.eventually_lt_const (show 8*(0:ℝ)^8 < 1 by norm_num),
    h₂.continuousWithinAt.tendsto.eventually_lt_const (show 4*(0:ℝ)^11 < width n by simpa using hw),
    h₃.continuousWithinAt.tendsto.eventually_lt_const
      (show 128*R^2*(0:ℝ)^6 < (width n)^2 by simpa using pow_pos hw 2)]
    with s hs hu hl ht hm
  change 0 < s at hs
  refine ⟨hs,le_of_lt hu,hw,width_le _,hR,?_,?_,hm.le⟩
  · linarith only [mul_le_mul_of_nonneg_right hl.le (pow_pos hs 4).le]
  linarith only [mul_le_mul_of_nonneg_right ht.le hs.le]

theorem family_chart (f : Fine s (width n) R) (g : Family L s R n) (c : ℂ)
    {N : Set ℂ} (hN : interior (closure N) = N)
    (h : frontier N ⊆ ⋃ i ∈ L, sphere i.1 i.2) :
    ∃ k : Chart N c (s/4) (s^12) (n*2),
      1000*beta (width n)*(1+k.cross.C) ≤ 1 ∧
      1000*beta (width n)*(s/4) ≤ k.cross.margin := by
  obtain ⟨ρ,hρ⟩ := choice f g c
  exact (show Window L N c s (width n) R ρ n from ⟨f,g,hρ,hN,h⟩).chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clearance
