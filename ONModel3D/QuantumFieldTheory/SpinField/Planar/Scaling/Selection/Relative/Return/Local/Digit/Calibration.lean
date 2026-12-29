module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Read

/-! The ordinary centered columns read the original orthonormal
packet inside the full energy-three space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection

open Critical Reference MeasureTheory Meet.Reading Stress Finset MvPowerSeries
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Outer Setup band)
open Letter.Packet.Field.Annulus.Symmetry (action fixed fixedEigen eigen eigen_finite mem_eigen
  action_eigen_starProjection)
open Stress.Insertion.Radial (Eigen flow_symm UnitRadius)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open LocalTest (regular)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v} {z : Level s he 3}

private theorem mode_at_three (i : EnergyIndex v 3) : modeVector v i.val ∈ eigen Q Δ 3 := by
  have h : Eigen (magneticExtension (normalizedKernel Q)) Δ (modeDegree v i.val)
      (modeVector v i.val) := (modeFrame v).law i.val
  rw [i.property] at h
  exact mem_eigen.mpr h

private theorem fixed_read (F : space Q Δ) (hF : F ∈ fixed v.system v.orthogonal)
    (i : EnergyIndex v 3) :
    ⟪F,modeVector v i.val⟫ =
      ∑ k, ⟪F,s.vector k⟫ * ⟪s.vector k,modeVector v i.val⟫ := by
  let _ : FiniteDimensional ℝ (eigen Q Δ 3) := eigen_finite v.system 3
  let P := (eigen Q Δ 3).starProjection F
  have hp : P ∈ fixedEigen v.system v.orthogonal 3 := by
    refine ⟨Submodule.starProjection_apply_mem _ _,?_⟩
    intro g
    have h := action_eigen_starProjection v.system v.orthogonal 3 g F
    rw [show action v.system v.orthogonal g F = F from hF g] at h
    exact h
  have hread (u : space Q Δ) (hu : u ∈ eigen Q Δ 3) : ⟪F,u⟫ = ⟪P,u⟫ := by
    have h := (eigen Q Δ 3).inner_left_of_mem_orthogonal hu
      ((eigen Q Δ 3).sub_starProjection_mem_orthogonal F)
    rwa [inner_sub_left,sub_eq_zero] at h
  let a := fun k => ⟪F,s.vector k⟫
  have hstate : P = s.state a := by
    apply sub_eq_zero.mp
    apply s.complete _ (Submodule.sub_mem _ hp (s.state_mode a))
    intro j
    rw [inner_sub_left,s.state_read,← hread _ (s.mode j).1]
    exact sub_self _
  rw [hread _ (mode_at_three i),hstate,Setup.state,sum_inner]
  exact sum_congr rfl fun k _ => real_inner_smul_left _ _ _

private theorem symmetric_read (x : ↥(v.U.Sym v.fixed)) (i : EnergyIndex v 3) :
    energyReadings he (v.U.I v.fixed x) i =
      ∑ k, (s.reading k).column x * ⟪s.vector k,modeVector v i.val⟫ := by
  let X := v.U.I v.fixed x
  let J := (observe_mode he i.val).some
  have hlocal (n : ℕ) : J.read (piece X n) =
      ∑ k, (s.reading k).read (piece X n) * ⟪s.vector k,modeVector v i.val⟫ := by
    obtain ⟨f,hf⟩ := v.representative (piece X n) (piece_local X n)
    obtain ⟨y,hy⟩ := v.U.slice_mem v.estimates n x
    have hF := Low.invariant v f (x := y) (hy.trans hf)
    rw [J.local_read hf,i.property,fixed_read (s := s) _ hF i,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [(s.reading k).local_read hf,mul_assoc]
  have hJ := J.controlled.read_sum X
  have hS : HasSum (fun n => ∑ k, (s.reading k).read (piece X n) *
        ⟪s.vector k,modeVector v i.val⟫)
      (∑ k, (s.reading k).read X * ⟪s.vector k,modeVector v i.val⟫) :=
    hasSum_sum fun k _ => ((s.reading k).controlled.read_sum X).mul_right _
  change J.read X = ∑ k, (s.reading k).read X * ⟪s.vector k,modeVector v i.val⟫
  exact hJ.unique (hS.congr_fun hlocal)

theorem centered_base (p : Projection z) (w : Letter.Period.Neutral s)
    (i : EnergyIndex v 3) (j : Fin r) :
    constantCoeff (p.row i (w.centered j)) = ⟪s.vector j,modeVector v i.val⟫ := by
  rw [p.base,w.centered_zero,symmetric_read (s := s)]
  have hpin (k : Fin r) : (s.reading k).column (s.dynamics.basis j) =
      if k = j then 1 else 0 := s.dynamics.split.pin k j
  simp [hpin,ite_mul]

private theorem lower_mode_orthogonal (j : Fin r) (i : ModeIndex Q Δ)
    (hi : modeDegree v i ≠ 3) : ⟪s.vector j,modeVector v i⟫ = 0 := by
  have ht : UnitRadius (1/2) := by constructor <;> norm_num
  have h := flow_symm v.system.geometry.conformal v.system.geometry.bounded ht
    (s.vector j) (modeVector v i)
  have hs := mem_eigen.mp (s.mode j).1 (1/2) ht
  have hm := (modeFrame v).law i (1/2) ht
  rw [hs,hm,real_inner_smul_left,real_inner_smul_right] at h
  have hd : modeDegree v i < 3 := lt_of_le_of_ne (modeDegree_range v i).2 hi
  have hh : (1/2:ℝ)^(3:ℝ) ≠ (1/2:ℝ)^(modeDegree v i) :=
    (Real.rpow_lt_rpow_of_exponent_gt ht.1 (by norm_num) hd).ne
  exact (mul_eq_mul_right_iff.mp h).resolve_left hh

theorem centered_gram (p : Projection z) (w : Letter.Period.Neutral s) (j k : Fin r) :
    (∑ i, constantCoeff (p.row i (w.centered j)) * constantCoeff (p.row i (w.centered k))) =
      if j = k then 1 else 0 := by
  simp only [centered_base]
  let b := (modeFrame v).basis
  let F (i : ModeIndex Q Δ) := ⟪s.vector j,modeVector v i⟫ * ⟪s.vector k,modeVector v i⟫
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun i => modeDegree v i = 3) F
  have hzero : (∑ i : {i : ModeIndex Q Δ // modeDegree v i ≠ 3}, F i.val) = 0 :=
    sum_eq_zero fun i _ => by simp only [F,lower_mode_orthogonal (s := s) j i.val i.property,zero_mul]
  rw [hzero,add_zero] at hsplit
  have hs : (∑ i : EnergyIndex v 3, F i.val) = ∑ i, F i := by
    convert hsplit using 1
    congr 1
    ext t
    simp only [mem_univ]
  change (∑ i : EnergyIndex v 3, F i.val) = _
  rw [hs]
  let J : band Q Δ := ⟨s.vector j,(mem_eigen.mp (s.mode j).1).band⟩
  let K : band Q Δ := ⟨s.vector k,(mem_eigen.mp (s.mode k).1).band⟩
  calc
    ∑ i, F i = ∑ i, ⟪J,b i⟫ * ⟪b i,K⟫ := by
      refine sum_congr rfl fun i _ => ?_
      change ⟪s.vector j,modeVector v i⟫ * ⟪s.vector k,modeVector v i⟫ =
        ⟪s.vector j,modeVector v i⟫ * ⟪modeVector v i,s.vector k⟫
      rw [real_inner_comm (modeVector v i) (s.vector k)]
    _ = ⟪J,K⟫ := b.sum_inner_mul_inner J K
    _ = _ := orthonormal_iff_ite.mp s.orthonormal j k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection
end
