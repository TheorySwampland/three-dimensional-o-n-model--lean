module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Strip.Balance
import Mathlib.Tactic.Linarith

/-! # Bounded physical support pays for strip multiplicities

A single extra lattice layer suffices on every face. The number
of allowed ray origins divided by the inverse mesh stays bounded
independently of the tested lattice point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal} {q : ℤ}

open Stress.Fixed
open Prediction.Magnetic
open Difference (step thicken)

namespace Strip

variable {S : LatticeFamily} {z : Spacing → Spacing} {p : RealTest}
    {w : Word} {b : Spacing} {e : Experiment ν}

variable {T : Stencil} {j M : ℕ}

def Within (T : Stencil) (j M : ℕ) : Prop := T.sites ⊆ box (M*(j+1))

theorem cut_mesh (j M : ℕ) : cut (mesh j) M = M*(j+1) := by
  change ⌊(M:ℝ) / ((j+1:ℕ):ℝ)⁻¹⌋₊ = _
  rw [div_inv_eq_mul,← Nat.cast_mul,Nat.floor_natCast]

theorem Within.scope_le (h : Within T j M) :
    scope T ⊆ box ((M+1)*(j+1)) := by
  intro x hx
  have hi : (M+1)*(j+1) = M*(j+1)+(j+1) := by rw [Nat.add_mul,one_mul]
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_Icc.mpr
  rcases Finset.mem_union.mp hx with hx|hx
  · have hx' := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (h hx) i)
    omega
  obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hx
  rcases Finset.mem_union.mp hk with hk|hk <;>
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hk <;>
    have hy' := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (h hy) i) <;>
    simp only [Pi.add_apply,Pi.sub_apply,step,Pi.single_apply] <;>
    split_ifs <;> omega

theorem Within.length_le (h : Within T j M) : length T ≤ (M+1)*(j+1) := by
  refine Finset.sup_le ?_
  intro x hx
  have he := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (h.scope_le hx) 1)
  omega

theorem Within.count_bound (h : Within T j M) (x : Site) :
    Solenoidal.count (length T) x ≤ ((M:ℝ)+2)*((j+1:ℕ):ℝ) := by
  refine (count_le _ _).trans ?_
  have he := Nat.cast_le (α := ℝ) |>.mpr h.length_le
  push_cast at he ⊢
  linarith only [he,Nat.cast_nonneg (α := ℝ) j]

theorem Within.ratio (h : Within T j M) (x : Site) :
    Solenoidal.count (length T) x / ((j+1:ℕ):ℝ) ≤ (M:ℝ)+2 :=
  (div_le_iff₀ (by positivity : (0:ℝ) < (j+1:ℕ))).mpr (h.count_bound x)

theorem Within.mass (h : Within T j M) (w : Word) (hb : (mesh j).val ≤ 1) :
    ∑ y ∈ scope T, |factor w (mesh j) y| * (mesh j).val^3 ≤ Magnetic.mass (M+1) := by
  let T' : Stencil := { T with sites := scope T }
  have he : inside T' (mesh j) (M+1) = scope T := by
    rw [inside,cut_mesh]
    exact Finset.filter_true_of_mem fun _ hx => h.scope_le hx
  exact he ▸ weight_bound T' (M+1) w hb

end Strip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end
