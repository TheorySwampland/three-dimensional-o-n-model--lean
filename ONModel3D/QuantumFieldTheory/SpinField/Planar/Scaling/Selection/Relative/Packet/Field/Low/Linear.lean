module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Susceptibility.Zero

/-! The actual marginal coefficients of an arbitrary real
direction. Its full-cell potential is centered and invariant,
and reads that direction at the top energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (fixed action)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {w : space Q Δ}
variable {r : ℕ} (s : Setup v r) (u : Fin r → ℝ)

open Meet.Restart.Layer (average advance shiftMap)
open Annulus.Symmetry (fixedEigen)
open Stress.Insertion.Radial (Lowest)
open Reference.Action.Series (term)
open NonGaussian (betaChi)
open Module

def potential : regular v.fixed :=
  Susceptibility.direction (fun d => term d s.dynamics.potential) u

def state : space Q Δ := ∑ i, u i • s.vector i

theorem state_mode : s.state u ∈ fixedEigen v.system v.orthogonal 3 :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (s.mode i)

theorem state_read (i : Fin r) : ⟪s.state u,s.vector i⟫ = u i := by
  simp [state,sum_inner,real_inner_smul_left,orthonormal_iff_ite.mp s.orthonormal]

theorem state_zero (hz : s.state u = 0) : u = 0 := by
  funext i
  rw [← s.state_read u i,hz,inner_zero_left]
  rfl

theorem potential_eq :
    s.potential u = v.U.I v.fixed (∑ i, u i • s.dynamics.basis i) := by
  simp only [potential,Susceptibility.direction,Evolution.potential,Action.Series.term_linear,
    s.dynamics.graph.tangent,map_sum,map_smul]

theorem symmetric : s.potential u ∈ v.U.Sym v.fixed := by
  rw [s.potential_eq]
  exact Subtype.property _

theorem mean : average v.fixed (s.potential u) = 0 := (s.symmetric u).1

theorem fixed : advance v.homogeneous v.estimates (s.potential u) = s.potential u := by
  rw [s.potential_eq,← v.U.reduced_apply]
  simp only [map_sum,map_smul,s.dynamics.split.fixed]

theorem read_top (i : Fin r) : (s.reading i).read (s.potential u) = u i := by
  have hj (j) : (s.reading i).column (s.dynamics.basis j) =
      if i=j then (1:ℝ) else 0 := s.dynamics.split.pin i j
  rw [s.potential_eq]
  change (s.reading i).column _ = _
  simp [map_sum,map_smul,hj]

theorem read_low (a : Observation v d w) (hw : Lowest w) (hd : d < 3) :
    a.read (s.potential u) = 0 := by
  have h := a.collect hw (s.potential u)
  rw [s.fixed] at h
  have h₁ := Low.Observation.factor_ne (one_lt_two.trans v.wide) hd
  exact (mul_eq_zero.mp (show (Low.Observation.factor m d - 1) * a.read (s.potential u) = 0 by
    rw [sub_mul,one_mul,← h,sub_self])).resolve_left (sub_ne_zero.mpr h₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup
end
