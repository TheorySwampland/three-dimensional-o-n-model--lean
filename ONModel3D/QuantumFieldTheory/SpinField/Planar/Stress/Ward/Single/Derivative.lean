module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Shear

/-! Differentiate a single stress insertion by translating the center.
In the inverted exterior coordinates this is the radial lowering generator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux.Single

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

open Stress.Geometry

variable {n : ℕ} {x : Point 2} {r : ℝ} {y w : Config 2 n}

theorem twist_size (hw : Good w) (i : Fin 3) (Δ s : ℝ)
    (hn : ∀ j, pole (w j) i s ≠ 0) :
    size Δ (twist w i s) = multiplier Δ w i s * size Δ w := by
  rw [size, multiplier, size, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [factor, div_mul_cancel₀ _ (Real.rpow_pos_of_pos (radius_pos (hw.2.1 k)) _).ne']
  rw [twist, inv_radius (hn k), Real.inv_rpow (radius_pos (hn k)).le,
    Real.rpow_neg (radius_pos (hn k)).le]

theorem shift_twist (x : Point 2) (y : Config 2 n) (r s : ℝ) (i : Fin 3) :
    inversion ∘ magnify r (x+s • axis i,y) =
      twist (inversion ∘ magnify r (x,y)) i (r*s) := by
  funext k
  simp only [Function.comp_apply, magnify, twist, pole, inv_twice, ← sub_sub,
    smul_sub, smul_smul]

theorem eventual_chart (hd : Function.Injective (Fin.cons x y))
    (he : ∀ j, 1 < radius (magnify r (x,y) j)) (i : Fin 3) :
    ∀ᶠ s : ℝ in 𝓝 0, Function.Injective (Fin.cons (x+s • axis i) y) ∧
      ∀ j, 1 < radius (magnify r (x+s • axis i,y) j) := by
  have hh : Tendsto (fun s : ℝ => x+s • axis i) (𝓝 0) (𝓝 x) := by
    simpa using (ray_deriv x (axis i)).continuousAt.tendsto
  have ho : ∀ᶠ u in 𝓝 x, Function.Injective (Fin.cons u y) := by
    have hc : Continuous fun u => (Fin.cons u y : Config 2 (n+1)) :=
      continuous_id.finCons (A := fun _ : Fin (n+1) => Point 2) continuous_const
    exact ((Fixed.Construction.isOpen_injective_config _).preimage hc).mem_nhds hd
  have hp : ∀ᶠ u in 𝓝 x, ∀ j, 1 < radius (magnify r (u,y) j) := by
    refine eventually_all.mpr fun j => ?_
    have hc : Continuous (fun u => radius (magnify r (u,y) j)) :=
      continuous_radius.comp (by unfold magnify; fun_prop)
    exact hc.continuousAt.tendsto.eventually_const_lt (he j)
  exact hh.eventually (ho.and hp)

open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {Z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2}

theorem single_derivative (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (B : ℝ) (A : Tensor) (l : Fin n → Fin 2)
    (hd : Function.Injective (Fin.cons x y)) (hr : 0 < r)
    (he : ∀ j, 1 < radius (magnify r (x,y) j)) (i : Fin 3) :
    fderiv ℝ (fun z => Shear.single K₀ Δ B A l (z,y)) x (axis i) =
      r⁻¹ ^ (-(n:ℝ)*Δ - 3) * (size Δ (inversion ∘ magnify r (x,y)) *
        (r * ⟪Shear.stressState (magneticExtension K₀) Δ B A,
          K (magneticExtension K₀) Δ l (inversion ∘ magnify r (x,y)) i⟫_ℝ)) := by
  let z := inversion ∘ magnify r (x,y)
  have hy := (Fin.cons_injective_iff.mp hd).2
  have hz : Good z := (external l (magnify_injective (p := (x,y)) hr hy) he).good
  have hc := magneticExtension_conformal hν hS h
  have hg := (Shear.single_smooth hν hS h A B l (p := (x,y)) hd).differentiableAt (by simp)
  have hm : DifferentiableAt ℝ (fun u => Shear.single K₀ Δ B A l (u,y)) x :=
    hg.comp x (f := fun u => (u,y)) (differentiableAt_id.prodMk (differentiableAt_const y))
  have hd₁ := through hm (axis i)
  have ht := (twist_state hc l hz i).scomp_of_eq (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).const_mul r) (by simp)
  have hd₂ := (hasDerivAt_const (0:ℝ) (Shear.stressState (magneticExtension K₀) Δ B A)).inner ℝ ht
  rw [inner_zero_left, add_zero, mul_one, real_inner_smul_right] at hd₂
  refine hd₁.unique (((hd₂.const_mul (size Δ z)).const_mul _).congr_of_eventuallyEq ?_)
  filter_upwards [eventual_chart hd he i] with s hs
  have hne (k : Fin n) : pole (z k) i (r*s) ≠ 0 := by
    have hp : pole (z k) i (r*s) = magnify r (x+s • axis i,y) k := by
      simp only [z, Function.comp_apply, magnify, pole, inv_twice, ← sub_sub,
        smul_sub, smul_smul]
    rw [hp]
    exact exterior_ne hs.2 k
  dsimp only [Function.comp_apply]
  rw [Shear.single_magnify hν hS h hr A B l (p := (x+s • axis i,y)) hs.1 hs.2,
    real_inner_smul_right]
  change _ * (size Δ (inversion ∘ magnify r (x+s • axis i,y)) * _) = _
  rw [shift_twist, twist_size hz i Δ (r*s) hne]
  ring

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
