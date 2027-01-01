module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Spacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Establish the common finite-volume comparison for a full two-hole test at any location. -/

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

theorem Range.contact (h : Range m n N) (hw : Space F w n N) (hw' : Space G w' n N)
    (hs : Receiver F w S a q M l s) (hs' : Receiver G w' T a' q' M' l' s')
    (hp : Supply S m K B C)
    (ht : F.t = G.t) (he : G.ν = F.ν) (hσ : σ ∈ Icc (exp (-m)) (exp m)) :
    Contact F G (Single.field F w 0 σ 0) (Single.field G w' 0 σ 0)
      ⌈exp F.t⌉₊ (S.B*B) C S.B K (exp (-(N/2))) (exp (-n)) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.prepare hw
  obtain ⟨hg,hj,hk,hr⟩ := h.grid
  have hm := h.large
  have hv : 0 ≤ F.t := by linarith only [hm,h₁]
  have hh : Cells F G B (mesh N) :=
    ⟨S.data.P.free,ht,he,hv,hs.prepared.smooth,hs'.prepared.smooth,h₂,
      (h.prepare hw').2.1,by linarith only [hg],hp.cost _ hv⟩
  have hu := Far.units (by linarith only [hm] : 1 ≤ m) (left_mem_Icc.mpr zero_le_one) hσ
  have ha : Far.coefficient S.B S.slope S.data.K*exp (2*m)^20 ≤ exp (42*m) :=
    ((hp.chart.mul ((Size.exact_exp _).nat 20)).grow
      (by push_cast; linarith only [hm] : _ ≤ 42*m)).le
  have hi := hh.source hu S.gain S.codim S.data.edge S.data.pos hs.outer hs'.outer
    (exp_pos _ : 0 < lower N) hw.inner hw'.inner hw.outer hw'.outer ha hg
  exact hh.contact hi hr hk S.data.edge S.data.pos.le (exp_pos _) h₃ hj
    (variation hm h.aperture h.radius hp.schedule.level hp.schedule.edge hp.price)
    hp.wall (hp.pressure F.t h₁) hp.positive

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
