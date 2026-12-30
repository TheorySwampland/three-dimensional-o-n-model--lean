module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Zero.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Stationary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Zero.Mirror

/-! A tensor of functionals which moves with the field. The pairing of an
entry with its reflection at time zero equals, up to a sign, a pairing at
two points on the third axis. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation Stress
open Selection.Letter.Packet.Field.Annulus (move)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Stress.Shear.Net (Space)
open Stress.Shear.Net.Law (motion)
open Report
open scoped Topology InnerProductSpace Matrix

variable {Q : FieldLaw 2}

/-- The tensor moves with the field under translations and orthogonal
transformations. -/
structure Covariant (Q : FieldLaw 2) (F : Point 2 → Fin 3 → Fin 3 → Space Q) : Prop where
  moves : ∀ x, MeasurePreserving (move x) Q.toMeasure Q.toMeasure
  turns : ∀ (O : Tensor) (hO : Oᵀ * O = 1), MeasurePreserving (motion 0 O hO) Q.toMeasure Q.toMeasure
  move : ∀ x y i j, Lp.compMeasurePreservingₗᵢ ℝ (move x) (moves x) (F y i j) = F (x+y) i j
  turn : ∀ (O : Tensor) (hO : Oᵀ * O = 1) x i j,
    Lp.compMeasurePreservingₗᵢ ℝ (motion 0 O hO) (turns O hO) (F x i j) =
      Parity.rotate O (F (O *ᵥ x)) i j

theorem Covariant.sub {F K : Point 2 → Fin 3 → Fin 3 → Space Q} (hF : Covariant Q F)
    (hK : Covariant Q K) : Covariant Q fun x i j => F x i j - K x i j where
  moves := hF.moves
  turns := hF.turns
  move x y i j := by rw [map_sub,hF.move,hK.move]
  turn O hO x i j := by
    rw [map_sub,hF.turn,hK.turn]
    simp only [Parity.rotate,smul_sub,Finset.sum_sub_distrib]

/-- The reflection of the time axis. -/
@[expose] def timeFlip : Tensor := Matrix.diagonal ![-1,1,1]

/-- The exchange of the first and the third axis. -/
@[expose] def axisSwap : Tensor := !![0,0,1;0,1,0;1,0,0]

theorem timeFlip_orthogonal : timeFlipᵀ * timeFlip = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [timeFlip,Matrix.mul_apply,Matrix.diagonal]

theorem axisSwap_orthogonal : axisSwapᵀ * axisSwap = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisSwap,Matrix.mul_apply,Fin.sum_univ_three]

theorem timeFlip_point (x : Point 2) : timeFlip *ᵥ x = Collision.Mirror.point 0 x := by
  funext i
  rw [Collision.Mirror.point_apply]
  fin_cases i <;> simp [timeFlip,Matrix.mulVec_diagonal]

theorem zeroMirror_motion : zeroMirror = motion 0 timeFlip timeFlip_orthogonal := by
  funext ω
  apply ContinuousLinearMap.ext
  intro f
  rw [Selection.Letter.Packet.Field.Plane.zeroMirror_apply]
  refine congrArg ω (SchwartzMap.ext fun y => ?_)
  rw [SchwartzMap.compSubConstCLM_apply,Selection.Letter.Packet.Field.Plane.mirror_test_apply,
    Selection.Letter.Packet.Field.Plane.point_zero]
  change _ = Stress.Shear.Net.Law.pull 0 timeFlipᵀ _ f y
  rw [Stress.Shear.Net.Law.pull_apply]
  have h : timeFlipᵀ = timeFlip := by rw [timeFlip,Matrix.diagonal_transpose]
  rw [h,sub_zero,add_zero,timeFlip_point]

/-- The sign of a component under the time reflection. -/
@[expose] def timeSign (i : Fin 3) : ℝ := if i = 0 then -1 else 1

theorem rotate_flip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : Fin 3 → Fin 3 → E) (i j : Fin 3) :
    Parity.rotate timeFlip v i j = (timeSign i * timeSign j) • v i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Parity.rotate,timeFlip,timeSign,Matrix.diagonal]

theorem rotate_swap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : Fin 3 → Fin 3 → E) (i j : Fin 3) :
    Parity.rotate axisSwap v i j = v (Equiv.swap 0 2 i) (Equiv.swap 0 2 j) := by
  fin_cases i <;> fin_cases j <;>
    simp [Parity.rotate,axisSwap,Fin.sum_univ_three,Equiv.swap_apply_def]

private theorem comp_congr {θ θ' : Field 2 → Field 2} (h : θ = θ')
    (hθ : MeasurePreserving θ Q.toMeasure Q.toMeasure)
    (hθ' : MeasurePreserving θ' Q.toMeasure Q.toMeasure) (X : Space Q) :
    Lp.compMeasurePreservingₗᵢ ℝ θ hθ X = Lp.compMeasurePreservingₗᵢ ℝ θ' hθ' X := by
  subst h
  rfl

theorem Covariant.flip {F : Point 2 → Fin 3 → Fin 3 → Space Q} (hF : Covariant Q F)
    (hθ : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) (x : Point 2) (i j : Fin 3) :
    Lp.compMeasurePreservingₗᵢ ℝ zeroMirror hθ (F x i j) =
      (timeSign i * timeSign j) • F (timeFlip *ᵥ x) i j := by
  rw [comp_congr zeroMirror_motion hθ (hF.turns _ timeFlip_orthogonal),hF.turn,rotate_flip]

theorem Covariant.pair {F K : Point 2 → Fin 3 → Fin 3 → Space Q} (hF : Covariant Q F)
    (hK : Covariant Q K) (x y : Point 2) (i j k l : Fin 3) :
    ⟪F x i j,K y k l⟫_ℝ = ⟪F 0 i j,K (y-x) k l⟫_ℝ := by
  have h₁ := hF.move x 0 i j
  have h₂ := hK.move x (y-x) k l
  rw [add_zero] at h₁
  rw [add_sub_cancel] at h₂
  rw [← h₁,← h₂,LinearIsometry.inner_map_map]

/-- The pairing with the reflection as a pairing along the third axis. -/
theorem Covariant.reflected {F : Point 2 → Fin 3 → Fin 3 → Space Q} (hF : Covariant Q F)
    (hθ : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) (x : Point 2) (i j : Fin 3) :
    ⟪Lp.compMeasurePreservingₗᵢ ℝ zeroMirror hθ (F x i j),F x i j⟫_ℝ =
      timeSign i * timeSign j * ⟪F 0 (Equiv.swap 0 2 i) (Equiv.swap 0 2 j),
        F (Pi.single 2 (2*x 0)) (Equiv.swap 0 2 i) (Equiv.swap 0 2 j)⟫_ℝ := by
  rw [hF.flip hθ,real_inner_smul_left,hF.pair hF]
  refine congrArg (timeSign i * timeSign j * ·) ?_
  have h := LinearIsometry.inner_map_map (Lp.compMeasurePreservingₗᵢ ℝ (motion 0 axisSwap axisSwap_orthogonal)
    (hF.turns _ axisSwap_orthogonal)) (F 0 i j) (F (x - timeFlip *ᵥ x) i j)
  rw [hF.turn,hF.turn,rotate_swap,rotate_swap,Matrix.mulVec_zero] at h
  have hp : axisSwap *ᵥ (x - timeFlip *ᵥ x) = Pi.single 2 (2*x 0) := by
    rw [timeFlip_point]
    funext l
    fin_cases l <;> simp [axisSwap,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Collision.Mirror.point_apply]
    ring
  rw [hp] at h
  exact h.symm

theorem entry_covariant {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {n : ℕ → ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (Stress.Fixed.Construction.Response.mesh (n i)))
      atTop (𝓝 Q)) (hQ : Q ∈ clusterLaws ν S p)
    (W : Stress.Fixed.Construction.Mesh.Grid.Window) (H : Stress.Fixed.Construction.Mesh.Grid.Marks)
    (k : ℕ) (hk : 1 ≤ (k:ℝ)) {M : ℝ} (hM : 1 ≤ M) (ε : Spacing) :
    Covariant Q (entry Q W H k hk M ε) := by
  have hm := Recovery.Plane.stationary hν hS
    (Stress.Fixed.Construction.Response.mesh_vanishing.comp hn) hl
  obtain ⟨N,J,hw⟩ := FirstZero.Heat.cluster_reconstructs hν hS hp hQ
  have ht (O : Tensor) (hO : Oᵀ * O = 1) :=
    Stress.Shear.Net.Law.motion_preserving 0 O hO (FirstZero.cluster_regular hν hS hp hQ) hw
  refine ⟨hm,ht,fun x y i j => ?_,fun O hO x i j =>
    entry_turn hν hS hp hn hl hQ W H k hk hM hm ε O hO (ht O hO) x i j⟩
  have h := entry_move hν hS hp hn hl hQ W H k hk hM hm ε
  rw [← h y,← h (x+y)]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℝ (move y) (hm y)
      (entry Q W H k hk M ε 0 i j)) (hm x),
    (hm x).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving (entry Q W H k hk M ε 0 i j) (hm y)),
    Lp.coeFn_compMeasurePreserving (entry Q W H k hk M ε 0 i j) (hm (x+y))] with ω h₁ h₂ h₃
  refine h₁.trans (h₂.trans (Eq.trans ?_ h₃.symm))
  exact congrArg (⇑(entry Q W H k hk M ε 0 i j)) ((Selection.Letter.Packet.Field.Annulus.move_add y x ω).trans
    (by rw [add_comm]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
