module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Cells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Obtain a small magnetic perturbation from a local oscillation bound and a finite cover. -/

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

theorem Cells.close (h : Cells F G K ρ) (hf : Load f g H R (2*ρ) ε)
    (hr : r ∈ Ioc (0:ℝ) 1) (hR : 1 ≤ R) (hb : (9*R)^3*(3*ε*K) ≤ r) :
    Close F.ν ⌈exp F.t⌉₊ (H*K) r (F.site f) (G.site g) := by
  have hi : 0 < ⌈exp F.t⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
  have hu := Report.unit_pos h.law hi
  have he := (abs_nonneg _).trans (hf.diff 0 0 (by
    rw [dist_self]
    linarith only [h.first,h.left,exp_pos (-F.t)]))
  have hK := (mul_pos F.cellUnit_pos hu).le.trans h.scale
  have hh (z : Site) : |G.site g z-F.site f z| * Report.unit F.ν ⌈exp F.t⌉₊ ≤ 3*ε*K := by
    refine (mul_le_mul_of_nonneg_right (h.error hf z) hu.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h.scale (by positivity)
  refine ⟨hu,hr,Frame.site_nonneg h.left hf.first.nonneg,fun z => ?_,fun z => ?_,
    fun I => (finite_sum hi hR hu hh ?_ I).trans hb⟩
  · rw [le_div_iff₀ hu]
    refine (mul_le_mul_of_nonneg_right (hf.first.site_le h.left z) hu.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h.scale ((hf.first.range 0).1.trans (hf.first.range 0).2)
  · rw [le_div_iff₀ hu]
    exact (hh z).trans ((le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by linarith only [hR] : 1 ≤ 9*R))).trans hb)
  intro z hz
  have h₁ := Source.Strong.Local.cover hR h.start
    ((le_add_of_nonneg_right (exp_pos _).le).trans (h.first.trans h.small)) hf.left
  have h₂ := Source.Strong.Local.cover hR (h.clock ▸ h.start : 0 ≤ G.t)
    ((le_add_of_nonneg_right (exp_pos _).le).trans (h.second.trans h.small)) hf.right
  rw [h₁.site_support h.left z hz,h₂.site_support h.right z (by rwa [← h.clock]),sub_zero]

theorem Load.mono (h : Load f g H R ρ ε) (he : ε ≤ η) : Load f g H R ρ η :=
  {h with diff := fun x y hxy => (h.diff x y hxy).trans he}

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
