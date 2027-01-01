module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamped
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exponential working radius absorbs all logarithmic displacements
encountered by the original packet. This includes the smaller cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}

open Moment.Chart (plain amplitude tail amplitude_pos amplitude_le tail_mem)
open Moment.Trial (SourceData Length Budget)
open Source.Expansion (affine)

open Source.Tail (Mixture Patch)
open Offset (widen)
variable {J : Site → ℝ} {v : ℝ} {i : Fin 3}

variable {T e ε P d κ : ℝ} {n : ℕ} {r : Rates}

structure Scale (F : Frame) (w : Window) (a p M C m R : ℝ) : Prop where
  domain : 5 ≤ m
  floor : 5 ≤ log R
  active : 2*m ≤ log R
  enough : 12*log R ≤ M
  cost : C ≤ R
  rate : p ≤ 1
  drift : Drift F M a p C

namespace Scale
variable (h : Base F Y w M a q p C l K R) (u : Scale F w a p M C m R)
include h u

theorem length (s : Shape 1 ρ L c ω) (d : Range 1 ρ L c x (2*m)) :
    Length F w ω M p R := by
  have hr := zero_lt_one.trans_le h.large
  refine Chart.lengths_bound s d (ω' := ω) (fun _ => by simp)
    ⟨h.packet.exponent.le,u.rate⟩ ?_ u.active ?_ u.enough
    ((exp_le_exp.mpr u.floor).trans_eq (exp_log hr)) ?_ ?_
  · linarith only [u.domain]
  · rw [exp_log hr]
    linarith only [h.radius,h.packet.test,h.packet.edge]
  · exact (log_le_log_iff (depth_pos c) hr).mp (d.center.trans u.active)
  rw [← log_le_log_iff (rpow_pos_of_pos d.unit.1 _) hr,log_rpow d.unit.1,
    neg_mul,← mul_neg]
  exact (mul_le_of_le_one_left (neg_nonneg.mpr (log_nonpos d.unit.1.le d.unit.2)) u.rate).trans
    (d.narrow.trans u.active)

theorem mark (hl : Length F w ω M p R) : Bound F w a R ω := by
  intro z hz
  have ha := h.packet.slice.size
  have hh := hl.bounds z hz (hz.trans (by linarith only [h.radius]))
  have hv := u.drift _ hh.1
  rw [abs_div,abs_of_pos ha,div_le_iff₀ ha]
  exact hv.trans ((mul_le_mul (mul_le_mul_of_nonneg_right u.cost ha.le)
    hh.2 (exp_pos _).le (mul_nonneg (zero_le_one.trans h.large) ha.le)).trans_eq (by ring))

theorem compare (hD : Offset.Delta Y T) (hT : 1 ≤ T)
    (hv : v ∈ Icc w.v w.u) (h₂ : v^2 ≤ l)
    (hb : 1 ≤ B) (s : Shape B ρ L c ω) (d : Range B ρ L c x m)
    (hg : Test B x g) (hj : ∀ z, |J z| ≤ 1) (i : Fin 3) :
    |readWeighted F (widen w v) ω g J i - readWeighted F w ω g J i| ≤
      4*T*R^113*v^(Y.σ/4)*a^2 := by
  obtain ⟨d',s'⟩ := rescale d hb s
  have hl := u.length h s' d'
  exact original h hD hT hv h₂ s' d' hl (u.mark h hl) hb hg hj i

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
