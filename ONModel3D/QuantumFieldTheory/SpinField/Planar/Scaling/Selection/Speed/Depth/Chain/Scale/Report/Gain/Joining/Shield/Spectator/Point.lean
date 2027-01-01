module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Leg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The magnetic leg of the original tree has a bounded local replacement. Its price is independent of the point, the wall, and the spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Tree
open scoped Topology Classical
open Network.Eliminate (low)
variable {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)]
    (hν : IsFreeBoundaryState betaChi ν)
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) (F : ∀ i, κ → Test i) (G : ℕ → κ → Outer)
    (h : Fits R T A B x)

open Equator.Rigid (axialUnit)
open Stress.Fixed.Construction.Visible.Endpoint (face_bound)

theorem mesh_ratio (b r : Spacing) (hr : r.val ≤ 1)
    {q : ℕ} (hq : 1 ≤ q) (he : q = ⌊r.val * b.val⁻¹⌋₊) :
    (meshRadius b:ℝ) ≤ 2/r.val*q := by
  have hv : 0 < r.val := r.property
  have ht : (1:ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hu : r.val * b.val⁻¹ < (q:ℝ)+1 := he.symm ▸ Nat.lt_floor_add_one _
  rw [meshRadius,Nat.cast_max,Nat.cast_one,max_le_iff,div_mul_eq_mul_div]
  constructor
  · exact (le_div_iff₀ hv).mpr (by linarith only [hr,ht])
  refine (Nat.floor_le (inv_nonneg.mpr b.property.le)).trans ?_
  rw [le_div_iff₀ hv,mul_comm _ r.val]
  linarith only [hu,ht]

theorem point_local (hν : IsFreeBoundaryState betaChi ν) (R : Spacing) (hr : R.val ≤ 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {s : Shape} {B : ℕ} {T A : ℝ} {x : Data s}
      (_ : Fits R T A B x) (i : Leg s),
      Local ν (box (exitAt R T B x (.inl i))) (leg hν R T (x.1 i).2.1 (x.1 i).2.2).val K := by
  have hv : 0 < R.val := R.property
  obtain ⟨K,_,hk⟩ := uniform_arm hν
    (show 1 ≤ 2/R.val from (le_div_iff₀ hv).mpr (by linarith only [hr]))
  refine ⟨max K 1,le_max_right _ _,?_⟩
  intro s B T A x h i
  let b := Identify.leg_mesh (spacing T) (x.1 i).2.1
  let q := entry R T B x (.inl i)
  have hq : 8 ≤ q := h.large _
  have he : q = ⌊R.val * b.val⁻¹⌋₊ := by
    rw [show b = spacing (T+Real.log (x.1 i).2.1.val) from (leg_spacing ..).symm,leg_radius]
    rfl
  have ha := hk b q (by omega) (mesh_ratio b R hr (by omega) he)
  have hm := (replace_one hν 0 (x.1 i).2.2 (show 0 < q by omega)).smul
    (axialUnit hν b).val
  refine ⟨_,hm.mono ?_,fun σ => ?_⟩
  · intro y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hy
    change (0:Site) + u ∈ box (exitAt R T B x (.inl i))
    rw [zero_add]
    exact Critical.Cut.box_subset (entry_exit h.pos R T x (.inl i)) hu
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (axialUnit hν b).property]
  exact ((mul_le_mul_of_nonneg_left (face_bound ..)
    (axialUnit hν b).property.le).trans ha).trans (le_max_left _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
