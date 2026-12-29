module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Lowering
import Mathlib.Analysis.Calculus.MeanValue

/-! Moving every letter along the same segment differentiates against one
state in the next lower band, independent of the word and its positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open Letter.Packet.Field.Annulus.Symmetry.Physical (triangle)
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ} {b w : Space G Δ} {n : ℕ}
    {x : Config 2 n} {v : Point 2}

theorem lowers (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : b ∈ Band G Δ d) (v : Point 2) :
    ∃ w ∈ Band G Δ (d-1), ∀ {m : ℕ} (l : Fin m → Fin 2) (z : Config 2 m), Good z →
      ⟪b,fderiv ℝ (state G Δ l) z (fun _ => v)⟫_ℝ = ⟪w,state G Δ l z⟫_ℝ := by
  choose y hy hk using band_lowers hc hb h
  refine ⟨∑ i, v i • y i,Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hy i),?_⟩
  intro m l z hz
  have hv : (fun _ : Fin m => v) = ∑ i, v i • translation m i := by
    funext a j
    simp [Finset.sum_apply,translation,axis,Pi.single_apply]
  rw [hv,map_sum,inner_sum,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,real_inner_smul_left,real_inner_smul_right]
  refine congrArg (v i * ·) ?_
  conv_rhs => rw [state,dite_eq_left hz]
  exact ((hk i).vector (hz.word l)).symm

theorem path_deriv (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hi : Function.Injective x) (ha : ∀ i, ∀ t : ℝ, x i + t • v ≠ 0)
    (hr : ∀ i, Interaction.radius (x i) + Interaction.radius v < 1)
    (hw : ∀ z : Config 2 n, Good z →
      ⟪b,fderiv ℝ (state G Δ l) z (fun _ => v)⟫_ℝ = ⟪w,state G Δ l z⟫_ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun r : ℝ => ⟪b,state G Δ l (x + r • fun _ => v)⟫_ℝ)
      ⟪w,state G Δ l (x + t • fun _ => v)⟫_ℝ t := by
  let u : Config 2 n := fun _ => v
  let z := fun r : ℝ => x + r • u
  have good : Good (z t) := by
    refine ⟨fun i j hij => hi (add_right_cancel (show x i + t • v = x j + t • v from hij)),
      fun i => ha i t, fun i => ?_⟩
    refine (triangle (x i) (t • v)).trans_lt (lt_of_le_of_lt ?_ (hr i))
    simp only [Geometry.interaction_radius, Geometry.radius_smul ht.1]
    exact add_le_add_right (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2) _
  have hz : HasDerivAt z u t := by
    simpa [z] using (((hasDerivAt_id' t).smul_const u).const_add x)
  have hh := (hasDerivAt_const t b).inner ℝ
    ((state_deriv hc l good).comp_hasDerivAt t hz)
  rw [inner_zero_left,add_zero,show ⟪b,fderiv ℝ (state G Δ l) (z t) u⟫_ℝ = _ from
    hw _ good] at hh
  exact hh

theorem agree {f g : ℝ → ℝ} (h₀ : f 0 = g 0)
    (h : ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun u => f u - g u) 0 r)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : f t = g t := by
  rcases ht.1.eq_or_lt with h'|h'
  · exact h' ▸ h₀
  have hd := fun u (hu : u ∈ Set.Icc (0 : ℝ) t) => h u ⟨hu.1,hu.2.trans ht.2⟩
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope (fun u => f u - g u) (fun _ => 0) h'
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => hd u (Set.Ioo_subset_Icc_self hu))
  simpa [h₀,div_eq_zero_iff,h'.ne',sub_eq_zero] using he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise
end
