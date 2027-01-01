module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Deviation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Work with independently prepared frames and a common physical aperture and budget. -/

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

variable {w' : Window} {a' q' M' l' s' : ℝ} {T : Scheme G.ν}
    {E A J' C' B' r : ℝ} {i : ℕ}

structure Agreement (F G : Frame) (w w' : Window) (σ d u B E A H K C r L R : ℝ) : Prop where
  pos : 0 < σ
  first : ∃ (S : Scheme F.ν) (a q M l s b : ℝ),
    Aperture F w S a q M l s b d u ∧ Budget S a b d σ s u B E ∧
    S.data.N = H ∧ S.slope*S.B ≤ A
  second : ∃ (T : Scheme G.ν) (a q M l s b : ℝ),
    Aperture G w' T a q M l s b d u ∧ Budget T a b d σ s u B E ∧ T.data.N = H
  step : ∃ i B' J, Contact F G (Single.field F w 0 σ 0) (Single.field G w' 0 σ 0)
    i B' C J K r u
  test : Signed F u (mark F u) (mark G u) L r
  bare : Local F u F.bare R

def pGap (K L C r E : ℝ) := E + K*L*(8*C+1)*r + E

def sensorGap (H K L R C r E B : ℝ) :=
  error H E B + 2*(K*L*(K*R))*(16*C+1)*r + error H E B

namespace Agreement

variable (h : Agreement F G w w' σ d u B E A H K C r L R)
include h

theorem base :
    |P F w 0 σ - P G w' 0 σ| ≤ pGap K L C r E := by
  obtain ⟨S,a,q,M,l,s,b,h₁,hb,_⟩ := h.first
  obtain ⟨T,a',q',M',l',s',b',h₂,hb',_⟩ := h.second
  obtain ⟨i,B',J,hp⟩ := h.step
  simp only [P,mul_zero,exp_zero,one_mul]
  have ht := hp.delta h.test
  have hu := (h₁.central h.pos).trans hb.change
  have hv := (h₂.central h.pos).trans hb'.change
  rw [abs_sub_comm] at hv
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add hu ht)) hv)

theorem point (hx : 10^8*d ≤ ‖x‖) :
    |Single.point F w 0 σ 0 x - Single.point G w' 0 σ 0 x| ≤ sensorGap H K L R C r E B := by
  obtain ⟨S,a,q,M,l,s,b,h₁,hb,hm,_⟩ := h.first
  obtain ⟨T,a',q',M',l',s',b',h₂,hb',hm'⟩ := h.second
  obtain ⟨i,B',J,hp⟩ := h.step
  have ht := hp.mixed h.test h.bare (h₁.separate hx)
  have hu := h₁.point hb h.pos hx
  have hv := h₂.point hb' h.pos hx
  have hs : site F x = site G x := by simp only [site,Source.Lattice.siteAt,hp.time]
  have ha : F.bare = G.bare := by rw [Frame.bare,Frame.bare,hp.equal,hp.time]
  rw [hm] at hu
  rw [hm',abs_sub_comm,sample,← hs,← ha] at hv
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add hu ht)) hv)

end Agreement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
