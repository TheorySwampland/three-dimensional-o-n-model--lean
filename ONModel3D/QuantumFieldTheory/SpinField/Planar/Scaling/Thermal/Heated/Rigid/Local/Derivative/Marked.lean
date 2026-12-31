module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Derivative.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Mark.Placement

/-! A bond insertion beside the oriented spin stays on the same unoriented edge. Its centered value measures the placement determinant with no additive error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {s : Sequence ν} {β C B N δ ε : ℝ} {a b x y z : Site}
    {K R r T n J k : ℕ} {l : Observable → ℝ}

open Insertion (centered)
open Mark (shiftedBond shiftedBond_eq gap)
open QFTInfra.Foundation

namespace Derivative

def foot (z : Site) (g : Flip) : Site := if g 0 then z - vector 0 1 else z

theorem foot_distance (z : Site) (g : Flip) : ‖foot z g-z‖ ≤ 1 := by
  unfold foot
  split
  · rw [sub_right_comm,sub_self,zero_sub,norm_neg,vector_norm,Nat.cast_one]
  · simp

theorem centered_turn (μ : Collision.State) (z : Site) (g : Flip) (σ : SpinConfiguration 2) :
    centered μ 0 (moveSpin z σ ∘ g.act) = shiftedBond μ (foot z g) 0 σ := by
  rw [shiftedBond_eq,centered]
  apply congrArg (· - _)
  rw [bondValue_apply,bondValue_apply]
  have hv : target ((0:Site),(0:Fin 3)) = vector 0 1 := by simp [target,vector]
  rw [hv]
  simp only [Function.comp_apply,moveSpin,Flip.act_zero,add_zero,Flip.act_vector,foot]
  cases hg : g 0
  · simp [target,vector]
  · simp only [ite_true,← sub_eq_add_neg]
    have hu : target (z-vector 0 1, (0:Fin 3)) = z := by simp [target,vector]
    rw [hu,real_inner_comm]

theorem oriented_bond (hi : Isotropic l) (hl : Reader β R l) (μ : Collision.State)
    (z y : Site) (g : Flip) (u : Site) :
    oriented l z y g (probe u * centered μ 0) =
      l (fun σ => cosine (dipole (z+g.act u) y) σ * shiftedBond μ (foot z g) 0 σ) / 2 := by
  let Z := shiftedBond μ (foot z g) 0
  have hc : Continuous Z := by
    rw [show Z = _ from shiftedBond_eq μ (foot z g) 0]
    exact (bondValue 2 _).continuous.sub continuous_const
  have hz (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (σ : SpinConfiguration 2) :
      Z (rotateConfig U σ) = Z σ := by
    unfold Z
    rw [shiftedBond_eq]
    simp only [bondValue_apply]
    exact congrArg (· - _) (U.inner_map_map _ _)
  rw [← hi.pair hl (z+g.act u) y hc hz]
  simp only [oriented,leg,Pi.mul_apply,centered_turn,probe,Function.comp_apply,Z]
  rfl

end Derivative

namespace Sequence.Window

open Local.Derivative (foot oriented_bond)
variable {A i : ℕ}

theorem marked (h : Window s i K A C) (z y : Site) (g : Flip) (u : Site)
    (hx : z+g.act u ∈ box (K*s.n i)) (hy : y ∈ box (K*s.n i)) :
    let X := probe u * centered (s.law i) 0
    let x := z+g.act u
    s.outerLeg i z y g X - s.ratio i x y * s.baseLeg i z y g X =
      gap (s.law i) (dipole (s.a i) (s.b i)) (foot z g) 0 (dipole x y) /
        (2*s.pair i x y*s.N i) := by
  have hi : Isotropic (s.l i) := response_isotropic h.row _ _ _
  have ht := h.pair_pos hx hy
  have hn := s.norm i
  dsimp only [outerLeg,baseLeg]
  rw [oriented_bond hi h.read,oriented_bond (mean_isotropic h.row) (expect_reader h.row 1)]
  unfold ratio
  unfold Sequence.l response mean gap
  unfold pair at ht ⊢
  field_simp

end Sequence.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
