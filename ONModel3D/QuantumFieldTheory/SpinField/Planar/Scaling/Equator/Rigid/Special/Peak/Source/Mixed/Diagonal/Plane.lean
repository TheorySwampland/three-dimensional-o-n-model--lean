module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Symmetry
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Place the readings on a line parallel to the negative diagonal mirror. Their reflected separations carry the desired one-variable kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Diagonal

open Filter MeasureTheory
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Peak.Wall (terminal tendsto_terminal)
open QFTInfra.LatticeMaximalCorrelation (Normal diagonalReflection)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin
open scoped Topology Classical

variable {k : Fin 3} {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {X : ℕ → Observable} {ι : Type} [Fintype ι]

open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

def plane (hk : k ≠ 2) : Normal := Normal.diag 2 k hk.symm 1 (.inl rfl)

def sign (k i : Fin 3) := decide (i ≠ 2 ∧ i ≠ k)

theorem mirror_lattice (hk : k ≠ 2) :
    (plane hk).mirror 0 = lattice (Equiv.swap 2 k) (sign k) := by
  rw [plane,Normal.diag_mirror]
  funext x i
  by_cases hi : i = 2
  · subst i
    simp [diagonalReflection,lattice,signedPermutation,sign,Stress.direction]
  by_cases hj : i = k
  · subst i
    simp [diagonalReflection,lattice,signedPermutation,sign,Stress.direction,hk]
  simp [diagonalReflection,lattice,signedPermutation,sign,Stress.direction,hi,hj,
    Equiv.swap_apply_of_ne_of_ne hi hj]

def line (k : Fin 3) (x : ℝ) : Point 2 :=
  Pi.single 2 (1/2-x) + Pi.single k (1/2+x)

def reflected (k : Fin 3) (x : ℝ) := cube (Equiv.swap 2 k) (sign k) (line k x)

theorem displacement (hk : k ≠ 2) (x y : ℝ) :
    line k x - reflected k y =
      Pi.single 2 (1-(x-y)) + Pi.single k (1+(x-y)) := by
  funext i
  by_cases hi : i = 2
  · subst i
    simp [line,reflected,cube,sign,Stress.direction,hk,hk.symm]
    ring
  by_cases hj : i = k
  · subst i
    simp [line,reflected,cube,sign,Stress.direction,hk,hk.symm]
    ring
  simp [line,reflected,cube,sign,Stress.direction,hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]

theorem separated (hk : k ≠ 2) (x y : ℝ) : line k x ≠ reflected k y := by
  intro he
  have h := displacement hk x y
  rw [he,sub_self] at h
  have h₁ := congrFun h 2
  have h₂ := congrFun h k
  simp [hk,hk.symm] at h₁ h₂
  linarith

theorem height (hk : k ≠ 2) (ht : Tendsto t u atTop) (x : ℝ) :
    ∀ᶠ j in u, (2:ℤ)*⌊(1/8:ℝ)*terminal (t j)⌋₊ ≤ (plane hk).ht (sites t j (line k x)) := by
  have ha := tendsto_pi_nhds.mp (placed ht (line k x)) 2
  have hb := tendsto_pi_nhds.mp (placed ht (line k x)) k
  have he : line k x 2 + line k x k = 1 := by simp [line,hk,hk.symm]; ring
  filter_upwards [(ha.add hb).eventually (Ioi_mem_nhds (show (1/2:ℝ) < line k x 2 + line k x k by rw [he]; norm_num)),
    (tendsto_terminal.comp ht).eventually_gt_atTop 0] with j hj hn
  let N := terminal (t j)
  let v := sites t j (line k x)
  have hN : 0 < N := hn
  have ht' : 1/2 < ((v 2:ℝ) + v k)/N := by
    change (1/2:ℝ) < Stress.position (mesh N) v 2 + Stress.position (mesh N) v k at hj
    simpa only [Stress.position,mesh_val hN,div_eq_mul_inv,add_mul,mul_comm (N:ℝ)⁻¹]
      using hj
  have h₀ := Nat.floor_le (show 0 ≤ (1/8:ℝ)*N by positivity)
  have hn' := (lt_div_iff₀ (by positivity : 0 < (N:ℝ))).mp ht'
  rw [plane,Normal.diag_ht,one_mul]
  change (2:ℤ)*⌊(1/8:ℝ)*N⌋₊ ≤ v 2 + v k
  exact_mod_cast (show (2:ℝ)*⌊(1/8:ℝ)*N⌋₊ ≤ (v 2:ℝ)+v k by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Diagonal
end
