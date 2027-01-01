module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Match
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Remove the common drive and return both endpoint readings to their original units. -/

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

theorem Agreement.kernel (h : Agreement F G w w' σ d u B E A H K C r L R)
    (hx : 10^8*d ≤ ‖x‖) (hf : ‖x‖ ≤ w.f) (hg : ‖x‖ ≤ w'.f) :
    |k F w 0 σ x - k G w' 0 σ x| ≤ A*sensorGap H K L R C r E B := by
  obtain ⟨S,a,q,M,l,s,b,h₁,_,_,hA⟩ := h.first
  obtain ⟨T,a',q',M',l',s',b',h₂,_⟩ := h.second
  obtain ⟨i,B',J,hp⟩ := h.step
  have he : drive F (Single.field F w 0 σ 0) (Single.length 0 σ 0) (-x) =
      drive G (Single.field G w' 0 σ 0) (Single.length 0 σ 0) (-x) := by
    simp only [drive,Single.field,Frame.source,Single.window,add_zero,hp.equal,hp.time,
      cut_one (zero_lt_one.trans_le h₁.outer) (show ‖-x‖ ≤ w.f by rwa [norm_neg]),
      cut_one (zero_lt_one.trans_le h₂.outer) (show ‖-x‖ ≤ w'.f by rwa [norm_neg])]
  have ha := drive_bound S.gain S.codim h.pos w x
  have ht : 1 ≤ 1+σ*Source.quadratic x :=
    le_add_of_nonneg_right (mul_nonneg h.pos.le (Source.quadratic_nonneg _))
  have hb := (ha.trans (mul_le_of_le_one_right
    (mul_nonneg S.positive.le (zero_le_one.trans S.gain.1))
    (rpow_le_one_of_one_le_of_nonpos ht (by norm_num)))).trans hA
  simp only [k,mul_zero,exp_zero,one_mul,neg_smul,one_smul]
  change |drive F (Single.field F w 0 σ 0) (Single.length 0 σ 0) (-x) *
    Single.point F w 0 σ 0 (-x) - drive G (Single.field G w' 0 σ 0) (Single.length 0 σ 0)
      (-x) * Single.point G w' 0 σ 0 (-x)| ≤ _
  rw [← he,← mul_sub,abs_mul]
  exact mul_le_mul hb (h.point (by rwa [norm_neg])) (abs_nonneg _) ((abs_nonneg _).trans hb)

theorem compose (F : Frame) (u v : ℝ) : rebase (rebase F u) v = rebase F (v+u) := by
  simp only [rebase,neg_add,exp_add,mul_pow,smul_smul,← mul_assoc]
  rw [add_comm v u,add_assoc]

theorem resize_compose (w : Window) (u v : ℝ) : resize (resize w u) v = resize w (v+u) := by
  simp only [resize,neg_add,exp_add,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
