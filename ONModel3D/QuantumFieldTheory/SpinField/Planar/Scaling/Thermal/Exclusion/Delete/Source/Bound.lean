module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source.Geometry

/-! With a gap around each cut, two scalar estimates on the two
sources suffice for the pointwise bounds on the true walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Critical.Cut (crossing mem_crossing)
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.Visible.Cut (boundary)
open Wall (vacuum)
open scoped Topology
open Single (depth)
open Wall (nearScale farScale Geometry)

variable {B K n : ℕ} {p : Wall.Pair} {d M : ℝ}

/-- The near source is measured on the finite free hole. The far
source is measured in the exterior with the outer cut in place. -/
structure Bound (p : Wall.Pair) (B K n : ℕ) (d M : ℝ) : Prop where
  near : DependsOn p.X (box (depth B K n true / 2) : Set Site)
  far : DependsOn p.Y (Source.far (depth B K n false))
  inside : nearScale B K d * (∫ σ, p.X σ ∂free (depth B K n true)) ≤ M
  outside : farScale B d * (∫ σ, Cover.density (Cover.second B n) σ * p.Y σ ∂vacuum) ≤ M

theorem density_nonneg (r : ℕ) (σ : SpinConfiguration 2) : 0 ≤ density r σ :=
  (Door.factor_pos ..).le

theorem cover (ht : Current.BoundedTwist) :
    ∃ C > (0 : ℝ), ∀ {B K n : ℕ} {p : Wall.Pair} {d M : ℝ},
      Geometry p B K n → 4 ≤ depth B K n true → Bound p B K n d M →
      Cover p B K n d (C * M) := by
  obtain ⟨C,hC,h⟩ := joint ht
  refine ⟨C,hC,?_⟩
  intro B K n p d M hg hr hm
  apply (Cover.iff_rim hg).mpr
  constructor
  · apply wall_event
    intro H hd hp
    have hu := h hr p.X H hm.near (hd.mono (rim_near hg hr)) p.near_nonneg hp
    have ha : 0 ≤ nearScale B K d := by unfold nearScale Ring.inner; positivity
    refine (mul_le_mul_of_nonneg_left hu ha).trans ?_
    have hn := integral_nonneg (μ := vacuum) (fun σ =>
      mul_nonneg (density_nonneg (depth B K n true) σ) (hp σ))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm.inside hC.le) hn)
    rw [show density (depth B K n true) = Cover.density (Cover.first B K n) from rfl]
    ring
  · apply wall_event
    intro H hd hp
    have hs := hd.mono (Finset.coe_subset.mpr (rim_far hg))
    have hu := h (outer_large hg) H p.Y hs hm.far hp p.far_nonneg
    rw [← density_free hs, second] at hu
    simp_rw [mul_comm (H _) (p.Y _)] at hu
    have ha : 0 ≤ farScale B d := by unfold farScale; positivity
    refine (mul_le_mul_of_nonneg_left hu ha).trans ?_
    have hn : 0 ≤ ∫ σ, Cover.density (Cover.second B n) σ * H σ ∂vacuum :=
      integral_nonneg fun σ => mul_nonneg (Door.factor_pos ..).le (hp σ)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm.outside hC.le) hn)
    ring

theorem eventual (ht : Current.BoundedTwist) (M : ℝ) :
    ∃ C > (0 : ℝ), ∀ {ι : Type*} (l : Filter ι) (u : ι → ℕ) (p : ι → Wall.Pair)
      {B K : ℕ} {d : ℝ}, Tendsto u l atTop → (∀ᶠ i in l, Geometry (p i) B K (u i)) →
      (∀ m > M, ∀ᶠ i in l, Bound (p i) B K (u i) d m) →
      ∀ᶠ i in l, Cover (p i) B K (u i) d C := by
  obtain ⟨C,hC,h⟩ := cover ht
  let m := max M 0 + 1
  have hm : 0 < m := (le_max_right ..).trans_lt (lt_add_one _)
  refine ⟨C * m,mul_pos hC hm,?_⟩
  intro ι l u p B K d hu hg hb
  by_cases hz : l = ⊥
  · simp [hz]
  have : NeBot l := ⟨hz⟩
  obtain ⟨i,hi⟩ := hg.exists
  filter_upwards [hg,hu.eventually (eventually_large hi.collar hi.size),
    hb m ((le_max_left ..).trans_lt (lt_add_one _))] with j hj hr hm'
  exact h hj hr hm'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source
end
