module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Frechet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Generator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound
public import UniqueCFT.Conformal.Kelvin.Test
public import UniqueCFT.Analysis.Newton
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Smoothness of the point states follows from smoothness of the mixed
kernel on separated configurations, including all position derivatives. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {m n : ℕ}

theorem good_open (n : ℕ) : IsOpen {x : Config 2 n | Good x} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hn : ∀ᶠ y in 𝓝 x, ∀ i, y i ≠ 0 := eventually_all.mpr fun i =>
    ((continuous_apply i).tendsto x).eventually_ne (hx.2.1 i)
  have hi : ∀ᶠ y in 𝓝 x, ∀ i, radius (y i) < 1 := eventually_all.mpr fun i =>
    ((continuous_radius.comp (continuous_apply i)).tendsto x).eventually_lt_const (hx.2.2 i)
  exact inter_mem ((Fixed.Construction.isOpen_injective_config n).mem_nhds hx.1) (hn.and hi)

theorem Good.eventually {x : Config 2 n} (hx : Good x) :
    ∀ᶠ y in 𝓝 x, Good y := (good_open n).mem_nhds hx

theorem radius_smooth {x : Point 2} (h : x ≠ 0) :
    ContDiffAt ℝ ∞ radius x := by
  have he : ContDiffAt ℝ ∞ (fun p : Point 2 => radius (p - 0)) x :=
    UniqueCFT.contDiffAt_radius_sub h
  simpa only [sub_zero] using he

theorem scale_smooth {x : Config 2 n} (hx : Good x) (Δ : ℝ) (s : Finset (Fin n)) :
    ContDiffAt ℝ ∞ (fun y : Config 2 n => ∏ i ∈ s, radius (y i) ^ (2*Δ)) x := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]

    have hi' : ContDiffAt ℝ ∞ (fun y : Config 2 n => radius (y i)) x :=
      ContDiffAt.comp (f := fun y : Config 2 n => y i) (g := radius) x (radius_smooth (hx.2.1 i)) (contDiffAt_apply ℝ _ i x)
    exact (hi'.rpow_const_of_ne (radius_pos (hx.2.1 i)).ne').mul ih

theorem joint_smooth {x : Config 2 n} (hx : Good x) (y : Config 2 m) :
    ContDiffAt ℝ ∞ (fun p : Config 2 n × Config 2 m =>
      Fin.append (inversion ∘ p.1) p.2) (x,y) := by
  refine contDiffAt_pi.mpr fun i => ?_
  cases i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left, Function.comp_apply]
    have he : ContDiffAt ℝ ∞ inversion (x i) := UniqueCFT.Kelvin.inv_smooth (hx.2.1 i)
    exact he.comp (x,y) ((contDiffAt_apply ℝ _ i x).comp (x,y) contDiffAt_fst)
  | right i =>
    simp only [Fin.append_right]
    exact (contDiffAt_apply ℝ _ i y).comp (x,y) contDiffAt_snd

theorem gram_smooth (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Good x) (r : Fin m → Fin 2) {y : Config 2 m} (hy : Good y) :
    ContDiffAt ℝ ∞ (fun p : Config 2 n × Config 2 m =>
      ⟪state G Δ l p.1, state G Δ r p.2⟫_ℝ) (x,y) := by
  have hs := ((scale_smooth hx Δ Finset.univ).inv
    ((hx.word l).scale_pos Δ).ne').comp (x,y) contDiffAt_fst

  have hg : ContDiffAt ℝ ∞ (spin G (n+m) (Fin.append l r))
      (Fin.append (inversion ∘ x) y) :=
    (hc.smooth _ _).contDiffAt ((Fixed.Construction.isOpen_injective_config _).mem_nhds
      ((hx.word l).joint_distinct (hy.word r)))
  refine (hs.mul (hg.comp (x,y) (joint_smooth hx y))).congr_of_eventuallyEq ?_
  filter_upwards [((good_open n).prod (good_open m)).mem_nhds (x := (x,y))
    ⟨hx,hy⟩] with p hp
  exact inner_state hc l hp.1 r hp.2

theorem state_smooth (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Good x) :
    ContDiffAt ℝ ∞ (state G Δ l) x :=
  Gram.Smooth.contDiffAt (s := {z | Good z})
    ⟨good_open n, fun _ ha _ hb => gram_smooth hc l ha l hb⟩ hx

theorem state_deriv (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Good x) :
    HasFDerivAt (state G Δ l) (fderiv ℝ (state G Δ l) x) x :=
  ((state_smooth hc l hx).differentiableAt (by simp)).hasFDerivAt

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
