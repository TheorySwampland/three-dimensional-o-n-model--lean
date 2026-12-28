module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Dilation

/-!
# Smooth radial pairings of a stress and a magnetic point

All reflected spectator points lie outside the closed sphere. The
polarization is linear at every distinct configuration.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Insertion.Radial Stress.Geometry
open scoped Topology ContDiff

variable {n : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {x : Config 2 n} {u : Point 2}

theorem magnet_distinct (hx : Good x) (hr : radius u < 1) :
    Function.Injective (Fin.cons u (inversion ∘ x)) := by
  refine Fin.cons_injective_iff.mpr ⟨?_, Insertion.Radial.inv_injective.comp hx.1⟩
  rintro ⟨j, hj⟩
  have ho : 1 < radius (inversion (x j)) := (hx.word (fun _ => 0)).outside j
  exact (hr.trans ho).ne (congrArg radius hj.symm)

theorem correlator_distinct (hx : Good x) (hu : u ≠ 0) (hr : radius u < 1) :
    Function.Injective (Fin.cons u (Fin.cons 0 (inversion ∘ x))) := by
  have h0 : radius (0 : Point 2) < 1 := by simp [radius]
  refine Fin.cons_injective_iff.mpr ⟨?_, magnet_distinct hx h0⟩
  rintro ⟨j, hj⟩
  revert hj
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [Fin.cons_zero]
    exact hu.symm
  · rw [Fin.cons_succ]
    exact fun he => (Fin.cons_injective_iff.mp (magnet_distinct hx hr)).1 ⟨k, he⟩

theorem radialFactor_smooth (hx : Good x) (Δ : ℝ) :
    ContDiffAt ℝ ∞ (radialFactor Δ) x :=
  (scale_smooth hx Δ Finset.univ).inv (size_pos Δ hx).ne'

private theorem inverse_smooth (hx : Good x) (u : Point 2) :
    ContDiffAt ℝ ∞ (fun p : Point 2 × Config 2 n => inversion ∘ p.2) (u, x) := by
  refine contDiffAt_pi.mpr fun j => ?_
  have he : ContDiffAt ℝ ∞ inversion (x j) := UniqueCFT.Kelvin.inv_smooth (hx.2.1 j)
  exact he.comp (u, x) ((contDiffAt_apply ℝ _ j x).comp (u, x) contDiffAt_snd)

theorem magnet_smooth_at (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (hr : radius u < 1) (i : Fin 2) (l : Fin n → Fin 2) :
    ContDiffAt ℝ ∞ (Function.uncurry (magnet G Δ i l)) (u, x) := by
  let f : Point 2 × Config 2 n → Config 2 (n + 1) := fun p => Fin.cons p.1 (inversion ∘ p.2)
  have hf : ContDiffAt ℝ ∞ f (u, x) := by
    refine contDiffAt_pi.mpr fun j => ?_
    cases j using Fin.cases with
    | zero =>
      simp only [f, Fin.cons_zero]
      exact contDiffAt_fst
    | succ j =>
      simp only [f, Fin.cons_succ]
      exact contDiffAt_pi.mp (inverse_smooth hx u) j
  have hG := (hg.smooth _ (Fin.cons (.inl i) (.inl ∘ l))).contDiffAt
    ((Fixed.Construction.isOpen_injective_config _).mem_nhds (magnet_distinct hx hr))
  exact ((radialFactor_smooth hx Δ).comp (u, x) contDiffAt_snd).mul (hG.comp (f := f) (u, x) hf)

theorem magnet_smooth (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (i : Fin 2) (l : Fin n → Fin 2) :
    ContDiffAt ℝ ∞ (Function.uncurry (magnet G Δ i l)) (0, x) :=
  magnet_smooth_at hg hx (by simp [radius]) i l

theorem correlator_smooth (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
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
        exact contDiffAt_pi.mp (inverse_smooth hx u) j
  have hG := (hg.smooth _ (Fin.cons (.inr A) (Fin.cons (.inl i) (.inl ∘ l)))).contDiffAt
    ((Fixed.Construction.isOpen_injective_config _).mem_nhds (correlator_distinct hx hu hr))
  exact ((radialFactor_smooth hx Δ).comp (u, x) contDiffAt_snd).mul (hG.comp (f := f) (u, x) hf)

theorem correlator_linear (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (hu : u ≠ 0) (hr : radius u < 1) (i : Fin 2) (l : Fin n → Fin 2) :
    IsLinearMap ℝ (fun A => correlator G Δ i l A u x) := by
  let L : Fin (n + 1) → Fin 2 ⊕ Tensor := Fin.cons (.inl i) (.inl ∘ l)
  have h := (hg.stress _ (Fin.cons (.inr 0) L) _ (correlator_distinct hx hu hr) 0).1
  simp only [Function.update_eq_self, Fin.update_cons_zero] at h
  constructor
  · intro A B
    unfold correlator
    rw [show G _ (Fin.cons (.inr (A + B)) L) _ = _ from h.map_add A B, mul_add]
  · intro t A
    unfold correlator
    rw [show G _ (Fin.cons (.inr (t • A)) L) _ = _ from h.map_smul t A, smul_eq_mul,
      smul_eq_mul, mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux
end
