module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Local.Patch
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Convert a local error per cell to total variation in the finite magnetic unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Price (Paid Packing bundle Hole)
open Single
open Stress.Fixed.Gap
open Stress.Fixed.Construction.WallGate
open Equator.Quiet.Profile.Insertion (CompactSource)
variable {ν : Construction.Mesh.Grid.Law} {i : ℕ} {Z W D U : Finset Site}
    {p₀ p₁ h₀ : Site → ℝ} {C B r : ℝ}

open Source.Expansion (raw)
variable {ι : Type} {b₀ : ι → Hole} {I : Finset ι} {η : ℝ}

open Equator.Quiet.Profile.Insertion (Edge cut_mem cut_zero cut_one)
variable {δ ρ τ σ D₀ : ℝ} {w' : Window}

open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

theorem finite_sum (hi : 0 < i) (hR : 1 ≤ R) (hu : 0 < L)
    (hb : ∀ z, |p₁ z-p₀ z| * L ≤ ε)
    (hs : ∀ z ∉ box (⌈3*R⌉₊*i), p₁ z-p₀ z = 0) (I : Finset Site) :
    (∑ z ∈ I, |p₁ z-p₀ z|)*L/(i:ℝ)^3 ≤ (9*R)^3*ε := by
  let W := box (⌈3*R⌉₊*i)
  have hh : (1:ℝ) ≤ i := by exact_mod_cast hi
  have he := Nat.ceil_lt_add_one (show 0 ≤ 3*R by linarith only [hR])
  have hc : (W.card:ℝ) ≤ (9*R)^3*(i:ℝ)^3 := by
    unfold W
    rw [← mul_pow,box_card]
    push_cast
    exact pow_le_pow_left₀ (by positivity)
      (by linarith only [hh,mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg i),
        mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg i)]) _
  have hj : 0 ≤ ε := (mul_nonneg (abs_nonneg _) hu.le).trans (hb 0)
  rw [div_le_iff₀ (by positivity : 0 < (i:ℝ)^3),Finset.sum_mul]
  calc
    _ ≤ ∑ z ∈ I, if z ∈ W then ε else 0 := by
      refine Finset.sum_le_sum fun z _ => ?_
      split_ifs with hz
      · exact hb z
      rw [hs z hz,abs_zero,zero_mul]
    _ = ((I.filter (· ∈ W)).card:ℝ)*ε := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((9*R)^3*(i:ℝ)^3)*ε :=
      mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card
        (show I.filter (· ∈ W) ⊆ W from fun _ h => (Finset.mem_filter.mp h).2))).trans hc) hj
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
