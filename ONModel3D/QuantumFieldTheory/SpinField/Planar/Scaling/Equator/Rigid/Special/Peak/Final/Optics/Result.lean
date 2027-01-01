module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Optics.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Step.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The physical chart fulfills the source hypotheses for
the single insertion estimates with one uniform constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Optics

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

theorem Optics.paired (s : Scene hν hS hp) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∃ B ≥ (1:ℝ), ∃ K ≥ (1:ℝ),
    ∀ r : Rates, s.Room r δ C₀ → ∀ γ ∈ Ioc (0:ℝ) (δ*r.b_f),
      ∃ N : ℝ, ∃ η > (0:ℝ), ∀ z, s.Valid z → N ≤ z.depth → z.ν ≤ η →
        let M := s.depth z.L z.R z.j
        let F := s.frame r z.L z.R z.j
        let w := s.window r z.L z.R z.j
        ∀ σ ∈ Icc (exp (-(γ*M))) (exp (γ*M)),
          Single.Data F w σ (1+3*γ*M) (exp (γ*M)) B (M/2) (K*exp (K*γ*M)) ∧
          ∀ t ∈ Icc (0:ℝ) (1+3*γ*M), ∀ c, ‖c‖ ≤ exp (γ*M) → ∀ d, ‖d‖ ≤ exp (γ*M) →
            Single.LocalSourceD F w t σ c d B (M/2) (K*exp (K*γ*M)) := by
  obtain ⟨B,hb⟩ := constants hν
  obtain ⟨K,hk,h⟩ := (polynomial hb.price.1).control
  refine ⟨1/20,by norm_num,1,le_rfl,B^2,one_le_pow₀ hb.price.1,K,hk,fun r hr γ hγ => ?_⟩
  have hd : (1:ℝ)/20 ≤ 1 := by norm_num
  have hb₄ := hr.outer.2.trans ((mul_le_of_le_one_left hr.exponent.1.le hd).trans (hr.exponent.2.trans hd))
  have hb₂ := hr.inner.2.trans ((mul_le_of_le_one_left hr.outer.1.le hd).trans hb₄)
  have hf := hr.field.2.trans ((mul_le_of_le_one_left hr.inner.1.le hd).trans hb₂)
  have he := hγ.2.trans (mul_le_of_le_one_right (by norm_num) hf)
  obtain ⟨N,η,hη,hh⟩ := Scene.Late.deep s 8
  refine ⟨N,η,hη,fun z hz hn hu => ?_⟩
  have hm₀ := hh z hz hn hu
  let M := s.depth z.L z.R z.j
  have hM : 0 ≤ M := (by norm_num : (0:ℝ) ≤ 8).trans hm₀
  have hm' := mul_nonneg hγ.1.le hM
  intro _ _ _ σ hσ
  rw [mul_assoc 3 γ M,mul_assoc K γ M]
  refine (data (F := s.frame r z.L z.R z.j) (w := s.window r z.L z.R z.j) hσ hm' hb (one_le_exp (mul_nonneg hr.field.1.le hM))
    (h _ hm') (L := M/2) ?_)
  linarith only [hm₀,mul_le_mul_of_nonneg_right he hM]

theorem Single.geometric (s : Scene hν hS hp) : Single.Geometric s := by
  obtain ⟨δ,hd,C,hc,B,hb,K,hk,h⟩ := paired s
  refine ⟨δ,hd,C,hc,B,hb,K,hk,fun r hr γ hγ => ?_⟩
  obtain ⟨N,η,hη,hq⟩ := h r hr γ hγ
  exact ⟨N,η,hη,fun z hz hn he σ hσ => (hq z hz hn he σ hσ).1⟩

theorem Single.geometric_outer (s : Scene hν hS hp) : Single.GeometricOuter s := by
  obtain ⟨δ,hd,C,hc,B,hb,K,hk,h⟩ := paired s
  refine ⟨δ,hd,C,hc,B,hb,K,hk,fun r hr γ hγ => ?_⟩
  obtain ⟨N,η,hη,hq⟩ := h r hr γ hγ
  exact ⟨N,η,hη,fun z hz hn he t ht σ hσ => (hq z hz hn he σ hσ).2 t ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
