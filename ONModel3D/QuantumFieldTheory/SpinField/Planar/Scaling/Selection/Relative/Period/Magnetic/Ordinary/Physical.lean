module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Physical

/-! Identify the ordinary kernel on separated integer configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary

open Selection.Return.Local
open Smooth (Label kernel totalEnergy)
open Response (siteRow magnification table_disjoint lattice_gap embed_dilate cylinder_draw fieldIntegral)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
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

open Letter.Period (StationaryCoordinates)

variable (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "τ" => residue a.drift M a.experiment.zero

theorem identified (ha : Smooth.Available s) (h : Vertex.Joint Q)
    {P : Fin q → Label s} {z : Fin q → space Q Δ}
    (hz : ∀ i, Represents (P i) (z i)) (hd₀ : ∀ i, 0 ≤ (P i).energy)
    {x : Fin q → Site} (hx : Function.Injective x) {R : Spacing} (hR : ∀ i j, i ≠ j →
      R.val+R.val ≤ QFTInfra.Foundation.radius (embed (x i)-embed (x j))) :
    τ (kernel a M P (siteRow x)) =
      moment v.system h (fun i => (P i).energy) z (fun i => embed (x i)) R := by
  let T := ((3*q:ℕ):ℝ)+4
  have hT : ((3*q:ℕ):ℝ) < T := lt_add_of_pos_right _ (by norm_num)
  obtain ⟨V⟩ := ha.2 T (by dsimp only [T]; linarith only [Nat.cast_nonneg (α := ℝ) (3*q)])
  let u (i) := Classical.choice ((hz i).table V)
  let X (n : ℕ) (i : Fin q) := (b^n) • embed (x i)
  have hX (n : ℕ) (i : Fin q) : X n i = embed ((width m)^n • x i) := by
    rw [embed_dilate,Nat.cast_pow]
  have hd (n) (i j : Fin q) (hij : i ≠ j) :
      (Dilation.mesh (magnification m n) R).val + (Dilation.mesh (magnification m n) R).val ≤
        QFTInfra.Foundation.radius (X n i - X n j) := by
    have hg := hR i j hij
    change (b^n)*R.val + (b^n)*R.val ≤ QFTInfra.Foundation.radius
      ((b^n) • embed (x i) - (b^n) • embed (x j))
    rw [← mul_add,← smul_sub,Geometry.radius_smul (by positivity : 0 ≤ b^n)]
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  have hb : 1 < b := one_lt_two.trans v.wide
  have ht : Tendsto (fun n => (b^totalEnergy P)^n *
      fieldIntegral (fun i => ((u i).test.field (X n i)).val))
        atTop (𝓝 (τ (kernel a M P (siteRow x)))) := by
    refine (cylinder_limit a M ha V hT hz u hx).congr' ?_
    filter_upwards [table_disjoint hx (fun i => (u i).n) hb] with n hn
    rw [cylinder_draw (fun i => (u i).test) _ hn]
    rw [show X n = _ from funext (hX n)]
    rfl
  have hp := replace_physical u h X R hz hd₀ hT hd ht
  refine tendsto_nhds_unique hp (tendsto_const_nhds.congr fun n => ?_)
  have hpow : (b^totalEnergy P)^n = (b^n)^totalEnergy P := by
    have hw : 0 < b := zero_lt_one.trans hb
    rw [← Real.rpow_mul_natCast hw.le,← Real.rpow_natCast_mul hw.le,mul_comm]
  rw [hpow]
  exact (moment_scale v.system h (fun i => (P i).energy) z (fun i => embed (x i))
    (magnification m n) R).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary
end
