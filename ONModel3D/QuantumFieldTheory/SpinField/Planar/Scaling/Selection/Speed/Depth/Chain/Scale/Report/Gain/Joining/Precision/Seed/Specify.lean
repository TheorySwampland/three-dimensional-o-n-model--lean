module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Cubic

/-! Select the prescribed cubic directions in the observations
themselves, before forming the center graph or stationary law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical Reference Meet.Reading
open Uniqueness.Rank.Radial.Wall.Read (space)
open Annulus.Symmetry (fixed fixedEigen)
open Stress.Insertion.Radial (Lowest)
open NonGaussian (betaChi)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    (B : OrthonormalBasis (Fin r) ℝ (fixedEigen v.system v.orthogonal 3))

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem setup_basis (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hi : Inner v) (he : Outer v) :
    ∃ s : Setup v r, s.orthonormalBasis = B := by
  obtain ⟨l,y,t,hy,hb⟩ := basis_below (v := v) B
  let z (i : Fin r) := (B i).val
  have hz (i) : z i ∈ fixedEigen v.system v.orthogonal 3 := (B i).property
  have ho : Orthonormal ℝ z := B.orthonormal.comp_linearIsometry
    (fixedEigen v.system v.orthogonal 3).subtypeₗᵢ
  let a := fun i => (he.observe le_rfl (hz i)).some
  let c := fun j => (he.observe (hy j).2.1.le (hy j).2.2).some
  have hx (i) : Lowest (z i) := lowest (v := v) hν hS hp hQ le_rfl (hz i)
  have hu (i) : Lowest (y i) := lowest (v := v) hν hS hp hQ (hy i).2.1.le (hy i).2.2
  have hm : 2 ≤ width m := by exact_mod_cast v.wide.le
  have hj (x) : LinearMap.pi (fun i => (a i).column)
      (v.U.reduced v.homogeneous v.estimates x) =
      LinearMap.pi (fun i => (a i).column) x := by
    funext i
    rw [LinearMap.pi_apply,LinearMap.pi_apply,(a i).reduced (hx i),
      Low.Observation.factor_top (zero_lt_two.trans v.wide),one_smul]
  obtain ⟨D⟩ := evolve v.U v.estimates v.homogeneous
    (LinearMap.pi fun i => (a i).column) (V := fun _ : Fin l => ℝ)
    (γ := fun i => Low.Observation.factor m (t i)) (fun i => (c i).column)
    v.interior hm (Observation.jointly a c) (Observation.onto a hi hz ho) hj
    (fun i => (c i).reduced (hu i)) (fun i => Low.Observation.factor_ne (one_lt_two.trans v.wide) (hy i).2.1)
    ⟨v.spatial,v.screen⟩ (v.decays (Observation.remainder a c hb))
  have hc : ∀ x ∈ fixedEigen v.system v.orthogonal 3, (∀ i, ⟪x,z i⟫ = 0) → x = 0 :=
    fun x hx' h => inner_self_eq_zero.mp (perpendicular (v := v) B x h ⟨x,hx'⟩)
  let s : Setup v r := ⟨z,hz,hx,ho,hc,a,D⟩
  exact ⟨s,DFunLike.ext _ _ fun i => Subtype.ext (s.orthonormalBasis_vector i)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end
