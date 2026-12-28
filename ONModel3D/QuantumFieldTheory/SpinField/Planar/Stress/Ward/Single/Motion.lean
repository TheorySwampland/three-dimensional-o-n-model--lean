module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Motion.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Reflection

/-! Only smoothness and linear polarization are needed in the mixed
stress-magnet radial pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace WardFlux

open QFTInfra.CFT Insertion.Radial

variable {n : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {x : Config 2 n} {u : Point 2}

theorem correlator_smooth_of_smooth (hs : Conservation.Smooth G) (hx : Good x)
    (hu : u ≠ 0) (hr : radius u < 1) (i : Fin 2) (l : Fin n → Fin 2) (A : Tensor) :
    ContDiffAt ℝ ∞ (Function.uncurry (correlator G Δ i l A)) (u, x) := by
  let f : Point 2 × Config 2 n → Config 2 (n + 2) := fun p => Fin.cons p.1 (Fin.cons 0 (inversion ∘ p.2))
  have hf : ContDiffAt ℝ ∞ f (u, x) := by
    refine contDiffAt_pi.mpr fun j => ?_
    cases j using Fin.cases with
    | zero =>
      simp only [f, Fin.cons_zero]
      exact contDiffAt_fst
    | succ j =>
      cases j using Fin.cases with
      | zero =>
        simp only [f, Fin.cons_succ, Fin.cons_zero]
        exact contDiffAt_const
      | succ j =>
        simp only [f, Fin.cons_succ]
        exact (UniqueCFT.Kelvin.inv_smooth (hx.2.1 j)).comp (u,x)
          ((contDiffAt_apply ℝ _ j x).comp (u,x) contDiffAt_snd)
  have hG := (hs _ (Fin.cons (.inr A) (Fin.cons (.inl i) (.inl ∘ l)))).contDiffAt
    ((Fixed.Construction.isOpen_injective_config _).mem_nhds (correlator_distinct hx hu hr))
  exact ((radialFactor_smooth hx Δ).comp (u, x) contDiffAt_snd).mul (hG.comp (f := f) (u, x) hf)

theorem correlator_linear_of_stress (ht : G.IsConservedTraceless) (hx : Good x)
    (hu : u ≠ 0) (hr : radius u < 1) (i : Fin 2) (l : Fin n → Fin 2) :
    IsLinearMap ℝ (fun A => correlator G Δ i l A u x) := by
  let L : Fin (n + 1) → Fin 2 ⊕ Tensor := Fin.cons (.inl i) (.inl ∘ l)
  have h := (ht _ (Fin.cons (.inr 0) L) _ (correlator_distinct hx hu hr) 0).1
  simp only [Function.update_eq_self, Fin.update_cons_zero] at h
  constructor
  · intro A B
    unfold correlator
    rw [show G _ (Fin.cons (.inr (A + B)) L) _ = _ from h.map_add A B, mul_add]
  · intro t A
    unfold correlator
    rw [show G _ (Fin.cons (.inr (t • A)) L) _ = _ from h.map_smul t A, smul_eq_mul,
      smul_eq_mul, mul_left_comm]

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
