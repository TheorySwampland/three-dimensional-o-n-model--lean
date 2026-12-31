module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Resample.Put
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Resample.Bond
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Path.Basic
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Continuous

/-! The free action in terms of internal bonds. The energy on the complement
of the cube depends only on the outside pattern, while the internal bond sum
translates back to the original box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Resample

open Cut (cube)
open ShortArm.Flag (axis bonds mem_bonds)
open ExternalField (Profile action source)
open scoped InnerProductSpace

variable {N : ℕ+} {Λ : Finset Site} {z : Site} {r : ℕ}

def pair (σ : Pattern N Λ) (x y : Site) : ℝ :=
  ∑ k, axis k σ x * axis k σ y

theorem pair_symm (σ : Pattern N Λ) (x y : Site) : pair σ x y = pair σ y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

def sourceAt (w : Profile N) (σ : Pattern N Λ) (x : Site) : ℝ :=
  ∑ k, w x k * axis k σ x

def region (β : ℝ) (w : Profile N) (U : Finset Site) (σ : Pattern N Λ) : ℝ :=
  β * (∑ e ∈ bonds U, pair σ e.1 (target e)) + ∑ x ∈ U, sourceAt w σ x

def outside (β : ℝ) (w : Profile N) (z : Site) (r : ℕ) (σ : Pattern N Λ) : ℝ :=
  region β w (Λ \ cube z r) σ

theorem action_region (β : ℝ) (w : Profile N) (σ : Pattern N Λ) :
    action β Λ w 0 σ = region β w Λ σ := by
  have ha (x : Site) (k : Fin N) : field Λ 0 σ x k = axis k σ x := by
    by_cases hx : x ∈ Λ <;> simp [field, axis, hx]
  unfold action region
  refine congrArg₂ (· + ·) (congrArg (β * ·) ?_) ?_
  · rw [bonds, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    change ⟪field Λ 0 σ e.1,field Λ 0 σ (target e)⟫_ℝ =
      if e.1 ∈ Λ ∧ target e ∈ Λ then pair σ e.1 (target e) else 0
    split_ifs with he
    · simp [pair, PiLp.inner_apply, ha, mul_comm]
    rcases not_and_or.mp he with hx | hy
    · simp [field,hx]
    simp [field,hy]
  · rw [← Finset.sum_coe_sort Λ (sourceAt w σ)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [sourceAt, axis]

theorem region_split (β : ℝ) (w : Profile N) {U : Finset Site} (hi : U ⊆ Λ)
    (σ : Pattern N Λ) :
    region β w Λ σ = region β w (Λ \ U) σ + region β w U σ +
      β * ∑ x ∈ U, ∑ y ∈ Directional.adjacent x ∩ (Λ \ U), pair σ x y := by
  rw [region, split_bonds hi (pair_symm σ), ← Finset.sum_sdiff hi (f := sourceAt w σ),
    region, region]
  ring

theorem region_out (β : ℝ) (w : Profile N) (hi : cube z r ⊆ Λ) (σ : Pattern N Λ)
    (τ : Pattern N (box r)) :
    region β w (Λ \ cube z r) (put hi σ τ) = outside β w z r σ := by
  refine congrArg₂ (· + ·) (congrArg (β * ·) (Finset.sum_congr rfl fun e he => ?_))
    (Finset.sum_congr rfl fun x hx => ?_)
  · obtain ⟨hx,hy⟩ := mem_bonds.mp he
    have hy' : target e ∉ cube z r := (Finset.mem_sdiff.mp hy).2
    simp only [pair, axis_out _ hi σ τ _ (Finset.mem_sdiff.mp hx).2, axis_out _ hi σ τ _ hy']
  · simp only [sourceAt, axis_out _ hi σ τ _ (Finset.mem_sdiff.mp hx).2]

theorem sum_cube_bonds (z : Site) (r : ℕ) (g : Site → Site → ℝ) :
    ∑ e ∈ bonds (cube z r), g e.1 (target e) =
      ∑ e ∈ bonds (box r), g (z + e.1) (z + target e) := by
  have hu : cube z r = move z (box r) := by
    ext y
    simp only [cube, move, Finset.mem_image, Finset.mem_map]
    rfl
  rw [hu, bonds, bonds, Finset.sum_filter, Finset.sum_filter, ← sum_move_incident]
  simp only [target, add_assoc, mem_move]
  rfl

theorem sum_inside (hi : cube z r ⊆ Λ) (σ : Pattern N Λ) (τ : Pattern N (box r)) :
    ∑ e ∈ bonds (cube z r), pair (put hi σ τ) e.1 (target e) =
      ∑ e ∈ bonds (box r), pair τ e.1 (target e) := by
  rw [sum_cube_bonds]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨hx,hy⟩ := mem_bonds.mp he
  have hy' : target e ∈ box r := hy
  simp only [pair, axis_in _ hi σ τ _ hx, axis_in _ hi σ τ _ hy']

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Resample
end
