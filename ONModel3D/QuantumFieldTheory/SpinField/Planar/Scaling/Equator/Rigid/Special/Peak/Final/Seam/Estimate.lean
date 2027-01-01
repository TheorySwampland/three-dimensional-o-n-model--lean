module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Settlement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Close the two endpoint estimates in common units with all error budgets evaluated. -/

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

structure Eligible (F : Frame) (w : Window) (S : Scheme F.ν) (m n N : ℝ) : Prop where
  space : Space F w n N
  schedule : Allow S m
  exponent : 1024*m ≤ n*S.data.σ
  receiver : ∃ a q M l s : ℝ, Receiver F w S a q M l s ∧ Size (2*m) a ∧ s ≤ 4*m

theorem compare (h : Range m n N) (hf : Eligible F w S m n N)
    (hg : Eligible G w' T m n N) (hp : Supply S m K B C)
    (hn : S.data.N = T.data.N) (ht : F.t = G.t) (he : F.ν = G.ν)
    (hi : Fixed F G (exp (-n)) (exp (-(N/2))))
    (hσ : σ ∈ Icc (exp (-m)) (exp m)) :
    |P F w 0 σ - P G w' 0 σ| ≤ exp (-(40*m)) ∧
    ∀ x : Point 2, 10^8*exp (-(2*m)) ≤ ‖x‖ → ‖x‖ ≤ lower N →
      |k F w 0 σ x - k G w' 0 σ x| ≤ exp (-(40*m)) := by
  obtain ⟨a,q,M,l,s,h₁,ha,hs⟩ := hf.receiver
  obtain ⟨a',q',M',l',s',h₂,ha',hs'⟩ := hg.receiver
  have hσ' := (exp_pos _).trans_le hσ.1
  have hu := Size.of_nonneg hσ'.le hσ.2
  have hh := h.contact hf.space hg.space h₁ h₂ hp ht he.symm hσ
  have ha₁ := h.aperture_mem hf.space h₁ hf.schedule
  have ha₂ := h.aperture_mem hg.space h₂ hg.schedule
  have hb₁ := hf.schedule.budget hs hu ha h.aperture hf.exponent
  have hb₂ := hg.schedule.budget hs' hu ha' h.aperture hg.exponent
  have h₃ := agreement ha₁ ha₂ hσ' hn le_rfl hb₁ hb₂
    (hf.schedule.charges hs ha h.aperture) hi hh
  obtain ⟨hp₀,hk₀⟩ := estimates h.large h.aperture h.radius hp.drive hf.schedule.sensor
    hp.ratio hp.charge
  exact ⟨h₃.base.trans hp₀,fun x hx hy =>
    (h₃.kernel hx (hy.trans hf.space.inner) (hy.trans hg.space.inner)).trans hk₀⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
