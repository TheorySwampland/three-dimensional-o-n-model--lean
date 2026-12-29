module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Root

/-! Keep the entire invariant energy-three basis in the output.
Its coordinates are the actual low readings of the center graph.
The law carried by the stationary block is a formal projective
law on the original alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (fixed action)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {w : space Q Δ}

open Annulus.Symmetry (fixedEigen mem_eigen)
open Stress.Insertion.Radial (Lowest flow_symm UnitRadius)
open NonGaussian (betaChi)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

theorem distinct (hd : d < 3) (hw : w ∈ fixedEigen v.system v.orthogonal d)
    {u : space Q Δ} (hu : u ∈ fixedEigen v.system v.orthogonal 3) : ⟪u,w⟫ = 0 := by
  have ht : UnitRadius (1/2) := by constructor <;> norm_num
  have he := flow_symm v.system.geometry.conformal v.system.geometry.bounded ht u w
  rw [(mem_eigen.mp hu.1) _ ht,(mem_eigen.mp hw.1) _ ht,
    real_inner_smul_left,real_inner_smul_right] at he
  have hn : (1/2:ℝ)^(3:ℝ) ≠ (1/2:ℝ)^d :=
    (Real.rpow_lt_rpow_of_exponent_gt ht.1 (by norm_num) hd).ne
  exact (mul_eq_mul_right_iff.mp he).resolve_left hn

structure Setup (v : Model Q Δ m A) (r : ℕ) where
  vector : Fin r → space Q Δ
  mode : ∀ i, vector i ∈ fixedEigen v.system v.orthogonal 3
  primary : ∀ i, Lowest (vector i)
  orthonormal : Orthonormal ℝ vector
  complete : ∀ x ∈ fixedEigen v.system v.orthogonal 3, (∀ i, ⟪x,vector i⟫ = 0) → x = 0
  reading : ∀ i, Observation v 3 (vector i)
  dynamics : Evolution v.U v.estimates v.homogeneous
    (LinearMap.pi fun i => (reading i).column)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem setup (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hi : Inner v) (he : Outer v) :
    ∃ r, Nonempty (Setup v r) := by
  obtain ⟨r,l,z,y,t,hz,ho,hy,hb⟩ := basis v.system v.orthogonal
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
  refine ⟨r,⟨⟨z,hz,hx,ho,?_,a,D⟩⟩⟩
  intro x hx' hv
  have hperp := hb x hx'.2 hv
    (fun i => distinct (v := v) (hy i).2.1 (hy i).2.2 hx')
  exact inner_self_eq_zero.mp
    ((band Q Δ).inner_left_of_mem_orthogonal (mem_eigen.mp hx'.1).band hperp)

theorem Setup.orbit {r : ℕ} (s : Setup v r) :
    Carries v.K (Center.Test.words v.estimates s.dynamics.Q) s.dynamics.F :=
  s.dynamics.orbit v.interior v.screen

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end
