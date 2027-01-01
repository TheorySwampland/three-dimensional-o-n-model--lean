module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Obtain the adjacent-clock price of the scalar plus its full delay integral. -/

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

open Selection.Observation.Estimate.Discrete (Raw tensor vector vector_sub)
open WallFilter (grad_sub)
open WallFilter.Lattice (pair_sub)
open Equator.Quiet.Profile.Insertion (Entries Edge)
variable {U V : Raw} {M K H : ℝ}

open Peak.Wall (terminal)
open Selection.Observation.Estimate.Discrete.Change.Coarse (trajectory)
open Stress.Fixed.Construction.Mesh
open WallFilter.Linear
open scoped Topology
variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Peak (Sample)
open Peak.Curvature (atStep scale)
variable {r : Rates} {j : ℕ} {q : Sample}

variable {δ C₀ γ N M' m n a q₀ c k₀ C B : ℝ} {s₀ : Scene hν hS hp} {z : Sample}

theorem physical (s₀ : Scene hν hS hp) : General s₀ := by
  obtain ⟨δ,hδ,C,hC,hu⟩ := Scene.uniform_and (Delay.prepared s₀) (interior s₀)
  refine ⟨δ,hδ,C,hC,fun r hr => ?_⟩
  filter_upwards [hu r hr] with γ h
  obtain ⟨⟨hγ,K,hK,H,hH,h₁⟩,h₂⟩ := h
  have hx := hr.annulus.1
  refine ⟨1+2*Delay.mass,le_add_of_nonneg_right (mul_nonneg two_pos.le Delay.mass_nonneg),
    ((Delay.late s₀ hx K H).and (h₂.and (h₁.and h₁.advance))).mono ?_⟩
  rintro z hz ⟨ht,hf,he,hg⟩
  let z' : Sample := {z with j := z.j+1}
  let M := s₀.depth z.L z.R z.j
  let M' := s₀.depth z'.L z'.R z'.j
  let m := r.b_x*M
  let n := r.b_x*M'
  obtain ⟨hm,hm',hk,hh⟩ := ht
  obtain ⟨h₃,h₄⟩ : M' ∈ Icc (99/100*M) (101/100*M) := adjacent hz hm
  have hj : n ∈ Icc (99/100*m) (101/100*m) := by
    unfold n m
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h₃ hx.le,
      mul_le_mul_of_nonneg_left h₄ hx.le]
  have hv : γ*M ≤ 2*(γ*M') := by
    linarith only [mul_le_mul_of_nonneg_left h₃ hγ.1.le,mul_nonneg hγ.1.le he.1]
  have hv' : γ*M ≤ m/1000 := by
    unfold m
    linarith only [mul_le_mul_of_nonneg_right hγ.2 he.1,mul_nonneg hx.le he.1]
  intro _ σ hσ
  have hs := (exp_pos _).trans_le hσ.1
  obtain ⟨h₅,h₆⟩ := hg.2.2.2.2 σ
    ⟨(exp_le_exp.mpr (neg_le_neg hv)).trans hσ.1,hσ.2.trans (exp_le_exp.mpr hv)⟩
  have ha := hg.2.1
  have hb := hg.2.2.1
  have hi := zero_le_one.trans hK
  have ho := zero_le_one.trans hH
  exact Delay.adjacent hf (he.2.2.2.1 σ hs.le) (hg.2.2.2.1 σ hs.le) h₅ h₆
    (mul_nonneg hi ha) (mul_nonneg ho ha)
    (Size.of_nonneg (mul_nonneg hi ha) ((mul_le_mul_of_nonneg_left hb hi).trans hk))
    (Size.of_nonneg (mul_nonneg ho ha) ((mul_le_mul_of_nonneg_left hb ho).trans hh))
    hm' hj hv' hσ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
