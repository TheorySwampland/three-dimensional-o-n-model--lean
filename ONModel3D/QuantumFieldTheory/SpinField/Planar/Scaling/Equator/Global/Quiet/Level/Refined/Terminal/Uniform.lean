module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Dilate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Mesh.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use one decay estimate at scale four to cover the entire range of latitude placements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Metric Filter Real
open Refined.Dyadic (Small Supports cost Decay)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Pointwise Topology Classical

variable {U A B : Set ℂ} {K : Finset (ℂ × ℝ)} {n : ℕ} {s R t C γ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}

open Loop (patch)
open Refined.Section (charge)

theorem charge_scale (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (U A B : Set ℂ)
    (s t : ℝ) :
    Section.charge (placed M (s*t)) x Ω U A B =
      Section.charge (placed M s) x Ω (t • U) (t • A) (t • B) := by
  have he (E : Set ℂ) : placed M (s*t) E = placed M s (t • E) := by
    change M ((s*t) • E) = M (s • t • E)
    rw [mul_smul]
  simp only [Section.charge,he,smul_set_union]

theorem cost_mono (hc : 0 ≤ C) (hg : 0 < γ) (hs : 0 < s)
    (ht : 0 < t) (hu : t ≤ 1) : Dyadic.cost C γ (t*s) ≤ Dyadic.cost C γ s := by
  have hm := mul_le_of_le_one_left hs.le hu
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (mul_pos ht hs).le hm hg.le) hc) hm (mul_pos ht hs).le (by positivity)

def Uniform (G : Ground H) (x : H) : Prop :=
  ∀ n : ℕ, ∀ R : ℝ, 12 ≤ R → ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ z ∈ patch, ∀ U A B, Dyadic.Small n s R U A B →
      |Section.charge (Table.net G z) x G.vacuum U A B| ≤ Dyadic.cost C γ s

theorem uniform (h : Dyadic.Decay (placed (planeNet G.net) 4) x G.vacuum) : Uniform G x := by
  intro n R hR
  obtain ⟨C,γ,hc,hg,h⟩ := h n R hR
  obtain ⟨a,ha,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨C,γ,hc,hg,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)]
    with s hs hu z hz U A B Hs
  let t := orbit z / 4
  have ht : 0 < t := div_pos (orbit_pos hz) (by norm_num)
  have ht' : t ≤ 1 := (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
    (by linarith only [(Strong.orbit_bounds hz).2])
  have hs' : 0 < s := hs
  have h₁ := hh (show t*s ∈ Ioo 0 a from ⟨mul_pos ht hs',(mul_le_of_le_one_left hs'.le ht').trans_lt hu⟩)
  rw [Table.net,show orbit z = 4*t by unfold t; ring,charge_scale]
  exact (h₁ _ _ _ (small_scale Hs ht ht')).trans (cost_mono hc.le hg hs' ht ht')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
