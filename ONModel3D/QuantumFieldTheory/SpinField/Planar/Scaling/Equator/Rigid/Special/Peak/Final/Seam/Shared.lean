module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Use the actual paired clock throughout the delay interval before time integration. -/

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

open Source (quadratic quadratic_nonneg)
open Source.Motion (D D_pos Q_nonneg)
open Source.Lattice (scalePrice)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one)
variable {ν : Construction.Mesh.Grid.Law} {σ : ℝ}

open Price (Paid)
open Source.Representation
open Source.Expansion (Schedule actual corrected)
open Source.Cloud (Slice)
variable {C B δ γ : ℝ}

open QFTInfra.LatticeMaximalCorrelation (shift_zero)
open Source.Insertion (point_bounded)
open Source.Expansion (counter counter_le)
variable {S : Scheme F.ν}

variable {m n p p' y₁ y₂ e j D₀ N Z A : ℝ}

open Stress.Fixed.Gap
open Equator.Quiet.Profile.Insertion (unit_cost expense)
variable {T : Scheme G.ν} {w' : Window} {a' q' M' l' s' : ℝ}

theorem shared (h : Range m n N) (hp : Paired (rebase F 1) G d C)
    (hd : N ≤ d) (hc : Size m C) (hv : v ∈ Icc (0:ℝ) (4*m)) :
    (rebase F (v+1)).t = (rebase G v).t ∧ (rebase F (v+1)).ν = (rebase G v).ν ∧
    Fixed (rebase F (v+1)) (rebase G v) (exp (-n)) (exp (-(N/2))) := by
  have hm := h.large
  have hn := h.aperture
  have hN := h.radius
  have hu : exp v*exp (-n) ∈ Ioc (0:ℝ) 1 := by
    rw [← exp_add]
    exact ⟨exp_pos _,exp_le_one_iff.mpr (by linarith only [hm,hn,hv.2])⟩
  have hh : |log (exp v*exp (-n))| ≤ d/64 := by
    rw [← exp_add,log_exp,abs_le]
    constructor <;> linarith only [hm,hn,hN,hd,hv.1,hv.2]
  obtain ⟨ht,he,hi⟩ := hp.translate hv.1 hu hh
  rw [compose] at ht he hi
  have hs := ((Size.exact_exp v).nat 3).mul (hc.mul (Size.exact_exp (-d)))
  exact ⟨ht,he,hi.mono (hs.grow
    (by push_cast; linarith only [hm,hn,hN,hd,hv.2] : _ ≤ -(N/2))).le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
