module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Definition

/-!
# Growth weaker than the three-dimensional Newton kernel

The smallness condition is stable under translations and reflections.
It suffices to impose it at finitely many points, since continuity
elsewhere gives it automatically.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

variable {f g : Space → ℝ} {x y : Space} {a b : ℝ} {i : Fin 3}

def SmallAt (f : Space → ℝ) (y : Space) : Prop :=
  Tendsto (fun x => dist x y * f x) (𝓝[≠] y) (𝓝 0)

theorem SmallAt.of_continuous (hf : ContinuousAt f x) : SmallAt f x := by
  have ht := (continuousAt_id.dist (continuousAt_const (y := x))).mul hf
  simpa only [id_eq,dist_self,zero_mul] using! ht.mono_left
    (nhdsWithin_le_nhds (s := ({x} : Set Space)ᶜ))

theorem SmallAt.of_abs (hf : SmallAt (fun t => |f t|) x) : SmallAt f x := by
  unfold SmallAt at *
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_zero_right,Real.norm_eq_abs,abs_mul,abs_of_nonneg dist_nonneg] using hf

theorem SmallAt.sub (hf : SmallAt f x) (hg : SmallAt g x) :
    SmallAt (fun t => f t - g t) x := by
  unfold SmallAt at *
  simpa only [mul_sub,sub_zero] using hf.sub hg

theorem SmallAt.isometry {u : Space → Space} (hu : Isometry u)
    (hf : SmallAt f (u x)) : SmallAt (fun t => f (u t)) x := by
  have ht : Tendsto u (𝓝[≠] x) (𝓝[≠] u x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hu.continuous.continuousAt.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t h
    exact fun he => h (hu.injective he)
  unfold SmallAt at *
  simpa only [Function.comp_def,hu.dist_eq] using hf.comp ht

def potential (S : Finset Space) (t : Space) : ℝ := ∑ p ∈ S, (dist t p)⁻¹

theorem potential_nonneg (S : Finset Space) (t : Space) : 0 ≤ potential S t :=
  Finset.sum_nonneg fun _ _ => inv_nonneg.mpr dist_nonneg

theorem potential_cont {S : Finset Space} (hx : x ∉ S) :
    ContinuousAt (potential S) x := by
  unfold potential ContinuousAt
  refine tendsto_finsetSum S (f := fun p t => (dist t p)⁻¹) fun p hp => ?_
  exact (continuousAt_id.dist continuousAt_const).inv₀ (dist_ne_zero.mpr (by
    exact fun he => hx ((show x = p from he).symm ▸ hp)))

theorem SmallAt.control (hf : SmallAt f x) {S : Finset Space} (hx : x ∈ S)
    (ha : 0 < a) : ∀ᶠ t in 𝓝[≠] x, f t ≤ a * potential S t := by
  unfold SmallAt at hf
  filter_upwards [hf.eventually_lt_const ha,self_mem_nhdsWithin] with t ht hne
  have hp : 0 < dist t x := dist_pos.mpr hne
  have hu : f t ≤ a * (dist t x)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hp,mul_comm]
    exact ht.le
  exact hu.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun p => (dist t p)⁻¹) (fun _ _ => inv_nonneg.mpr dist_nonneg) hx) ha.le)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
