module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Combine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An admissible list of exponents is stable under relaxing
the upper ratios and lowering the threshold for the aperture.
The choice precedes the curvature rate and the visiting sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter Real Set Stress.Fixed
open Peak Peak.Curvature
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

namespace Scene

variable {s : Scene hν hS hp} {r : Rates} {δ C₀ δ' C₁ : ℝ}

theorem relax (h : s.Room r δ C₀) (hd : δ ≤ δ') (hc : C₁ ≤ C₀) :
    s.Room r δ' C₁ :=
  ⟨⟨h.exponent.1,h.exponent.2.trans hd⟩,h.width,
    ⟨h.outer.1,h.outer.2.trans (mul_le_mul_of_nonneg_right hd h.exponent.1.le)⟩,
    ⟨h.inner.1,h.inner.2.trans (mul_le_mul_of_nonneg_right hd h.outer.1.le)⟩,
    ⟨h.field.1,h.field.2.trans (mul_le_mul_of_nonneg_right hd h.inner.1.le)⟩,
    ⟨h.sensor.1,h.sensor.2.trans (mul_le_mul_of_nonneg_right hd h.field.1.le)⟩,
    ⟨h.annulus.1,h.annulus.2.trans (mul_le_mul_of_nonneg_right hd h.sensor.1.le)⟩,
    hc.trans h.factor⟩

theorem room (s : Scene hν hS hp) (hd : 0 < δ) (C₀ : ℝ) :
    ∃ r : Rates, s.Room r δ C₀ := by
  let b := min δ (s.initial.g.c / 16)
  have hb : 0 < b := lt_min hd (div_pos s.initial.g.rate (by norm_num))
  have hg : 16*b ≤ s.initial.g.c := by
    linarith only [show b ≤ s.initial.g.c / 16 from min_le_right ..]
  let k := δ*b
  let j := δ*k
  let f := δ*j
  let m := δ*f
  let x := δ*m
  have hk := mul_pos hd hb
  have hj := mul_pos hd hk
  have hf := mul_pos hd hj
  have hm := mul_pos hd hf
  exact ⟨⟨b,k,j,f,m,x,C₀⟩,⟨hb,min_le_left ..⟩,hg,⟨hk,le_rfl⟩,⟨hj,le_rfl⟩,⟨hf,le_rfl⟩,
    ⟨hm,le_rfl⟩,⟨mul_pos hd hm,le_rfl⟩,le_rfl⟩

def Uniform (s : Scene hν hS hp) (A : Rates → ℝ → Prop) : Prop :=
  ∃ d ∈ Ioc (0:ℝ) 1, ∃ c ≥ (1:ℝ), ∀ r : Rates, s.Room r d c →
    ∀ᶠ γ in 𝓝[>] (0:ℝ), A r γ

theorem uniform_and {A B : Rates → ℝ → Prop} (ha : s.Uniform A) (hb : s.Uniform B) :
    s.Uniform (fun r γ => A r γ ∧ B r γ) := by
  obtain ⟨a,ha,c,hc,h₁⟩ := ha
  obtain ⟨b,hb,d,_,h₂⟩ := hb
  exact ⟨min a b,⟨lt_min ha.1 hb.1,(min_le_left ..).trans ha.2⟩,max c d,
    hc.trans (le_max_left ..),fun r hr =>
      (h₁ r (relax hr (min_le_left ..) (le_max_left ..))).and
        (h₂ r (relax hr (min_le_right ..) (le_max_right ..)))⟩

theorem apply_rates (hl : Prices hν hS hp) (ht : s.LocalTests)
    (hx : s.Uniform s.ExchangeLaw) (hy : s.Uniform s.RawBound) :
    Outcome ν S p := by
  obtain ⟨a,ha,c,_,h₁⟩ := uniform_and hx hy
  obtain ⟨b,hb,d,_,h₂⟩ := ht
  obtain ⟨r,hr⟩ := s.room (lt_min ha.1 hb.1) (max c d)
  have h := relax hr (min_le_left ..) (le_max_left ..)
  obtain ⟨γ,hx,hy⟩ := (h₁ r h).exists
  obtain ⟨w⟩ := exists_cutoff
  obtain ⟨V,hv,hV,hg⟩ := h₂ r (relax hr (min_le_right ..) (le_max_right ..))
  obtain ⟨U,ho,hF,hu,A,hβ,ε,he,M,hm⟩ := combine ha.2 h hv hV hx hy w
  exact (s.narrow U ho hF).outcome hl A hβ w he M
    (hg U ho hF hu hβ M.identity hm)

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
