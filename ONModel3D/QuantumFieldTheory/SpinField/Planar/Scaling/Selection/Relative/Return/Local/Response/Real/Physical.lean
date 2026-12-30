module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window

/-! At any distinct integer positions the real neutral kernel is exactly
the moment of the original physical cubic insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference MeasureTheory Filter Stress Finset
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Packet.Field.Annulus.Symmetry (mem_eigen)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Insertion.Radial (Eigen flow UnitRadius)
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "G" => magneticExtension (normalizedKernel Q)
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "b" => (width m:ℝ)

open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open StatisticalMechanics (move)
open Letter.Period (StationaryCoordinates)

theorem table_disjoint {x : Fin q → Site} (hx : Function.Injective x) (d : Fin q → ℕ)
    (hb : 1 < (width m:ℝ)) :
    ∀ᶠ n in atTop, Pairwise fun i j =>
      Disjoint (move ((width m)^n • x i) (box (d i))) (move ((width m)^n • x j) (box (d j))) := by
  have h₁ : ∀ᶠ n in atTop, ∀ i j, (d i:ℝ) + d j < (width m:ℝ)^n :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      (tendsto_pow_atTop_atTop_of_one_lt hb).eventually (eventually_gt_atTop _)
  filter_upwards [h₁] with n hn i j hij
  refine disjoint_left.mpr fun y hy hz => ?_
  rw [mem_move_box] at hy hz
  have he := norm_sub_le (y-(width m)^n • x j) (y-(width m)^n • x i)
  rw [sub_sub_sub_cancel_left] at he
  exact (hn j i).not_ge ((dilated_gap (m := m) hx n i j hij).trans (he.trans (add_le_add hz hy)))

theorem embed_dilate (x : Site) (k : ℕ) : embed (k • x) = (k:ℝ) • embed x := by
  rw [map_nsmul,Nat.cast_smul_eq_nsmul]

theorem lattice_gap {x y : Site} (hx : x ≠ y) : 1 ≤ QFTInfra.Foundation.radius (embed x-embed y) := by
  rw [← map_sub]
  exact (integer_gap hx).trans ((embed_norm _).ge.trans (Collision.norm_le_radius _))

variable (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Letter.Period.Neutral s)

theorem neutral_lattice (ha : Smooth.Available s) (h : Vertex.Joint Q) (I : Fin q → Fin r)
    {x : Fin q → Site} (hx : Function.Injective x) {R : Spacing} (hR : R.val+R.val ≤ 1) :
    neutralKernel a M p w I (siteRow x) =
      insertionMoment v.system h (fun i => s.vector (I i)) (fun i => embed (x i)) R := by
  let T := ((3*q:ℕ):ℝ)+4
  have hT : ((3*q:ℕ):ℝ) < T := lt_add_of_pos_right _ (by norm_num)
  obtain ⟨V⟩ := ha.2 T (by dsimp only [T]; linarith only [Nat.cast_nonneg (α := ℝ) (3*q)])
  let u (i) := Classical.choice (finite_match V (I i))
  let X (n : ℕ) (i : Fin q) := (b^n) • embed (x i)
  have hX (n : ℕ) (i : Fin q) : X n i = embed ((width m)^n • x i) := by
    rw [embed_dilate,Nat.cast_pow]
  have hd (n) (i j : Fin q) (hij : i ≠ j) :
      (Dilation.mesh (magnification m n) R).val + (Dilation.mesh (magnification m n) R).val ≤
        QFTInfra.Foundation.radius (X n i - X n j) := by
    have hg := hR.trans (lattice_gap (hx.ne hij))
    change (b^n)*R.val + (b^n)*R.val ≤ QFTInfra.Foundation.radius
      ((b^n) • embed (x i) - (b^n) • embed (x j))
    rw [← mul_add,← smul_sub,Geometry.radius_smul (by positivity : 0 ≤ b^n)]
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  have hb : 1 < b := one_lt_two.trans v.wide
  have ht : Tendsto (fun n => (b^n)^(3*q) *
      fieldIntegral (fun i => ((u i).field (X n i)).val))
        atTop (𝓝 (neutralKernel a M p w I (siteRow x))) := by
    refine (cylinder_limit a M p w ha V hT I u hx).congr' ?_
    filter_upwards [table_disjoint hx (fun i => (u i).n) hb] with n hn
    rw [cylinder_draw u _ hn]
    rw [show X n = _ from funext (hX n)]
    rfl
  have hp := replace_physical u h X R (fun i => mem_eigen.mp (s.mode (I i)).1) hT hd ht
  exact tendsto_nhds_unique hp (tendsto_const_nhds.congr fun n =>
    (insertionMoment_scale v.system h (fun i => s.vector (I i)) (fun i => embed (x i))
      (magnification m n) R).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
