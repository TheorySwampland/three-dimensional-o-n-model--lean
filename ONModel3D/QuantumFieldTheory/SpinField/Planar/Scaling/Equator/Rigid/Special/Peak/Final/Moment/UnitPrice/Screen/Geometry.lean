module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The field cutoff contains the screening region and the probe.
Both remain inside the interval of admissible logarithmic lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.UnitPrice.Screen

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (driveTest)
open Moment.Trial (Tails Envelope schedule)
open Moment.Guard (Scope)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c y : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n j P k : ℕ}
variable {S₀ : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S₀} {hp : p₀ ≠ 0}
    {O : Set (FieldLaw 2)} {Z W η : ℝ} {N : ℕ}

variable (h : Ready F S w M a q p D l m e A E X K C α β n)
    (u : Range 1 ρ L c x m) (s : Shape 1 ρ L c ω)

include h

theorem domain : 2*exp m ≤ w.f := by
  have hm := h.epoch
  refine le_trans ?_ h.widths.field
  have he : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [hm]

include u

theorem size : depth x ≤ w.f ∧ 2*L ≤ w.f := by
  have h₁ := (log_le_iff_le_exp (depth_pos x)).mp u.support
  have h₂ := (log_le_iff_le_exp (zero_lt_one.trans_le u.size)).mp u.wide
  have he := domain h
  exact ⟨by linarith only [h₁,he,exp_pos m],by linarith only [h₂,he]⟩

theorem visible (hy : ‖y‖ ≤ depth x) : ‖y‖ ≤ 4*w.L := by
  have hl := h.packet.edge
  linarith only [hy,(size h u).1,hl,norm_nonneg y]

omit u in
theorem floor (u' : Range 1 1 L c x m) (s' : Shape 1 1 L c ω)
    (hy : min ‖c‖ ‖x-c‖ ≤ 5*L) :
    (∀ y : Point 2, ‖y‖ ≤ min (depth x) L/4 → Chart.floor A ≤ profile F w ω y) ∨
    (∀ y, dist y x ≤ min (depth x) L/4 → Chart.floor A ≤ profile F w ω y) := by
  obtain ⟨hx,hl⟩ := size h u'
  have hL := zero_lt_one.trans_le u'.size
  have hv := min_le_right (depth x) L
  rcases min_le_iff.mp hy with h₀|h₀
  · left
    intro y hh
    exact Chart.field_floor h.optics.price s' u'.size h.packet.test
      (by linarith only [hl,hL,hh,hv]) (by linarith only [norm_sub_le y c,hL,h₀,hh,hv])
  right
  intro y hh
  rw [dist_eq_norm] at hh
  have hw : 2*depth x ≤ w.f := (mul_le_mul_of_nonneg_left
    ((log_le_iff_le_exp (depth_pos x)).mp u'.support) zero_le_two).trans (domain h)
  unfold depth at hw
  refine Chart.field_floor h.optics.price s' u'.size h.packet.test ?_ ?_
  · linarith only [norm_sub_norm_le y x,hw,hl,hv,hh,hL]
  have ht := dist_triangle y x c
  simp only [dist_eq_norm] at ht
  linarith only [ht,h₀,hv,hh,hL]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.UnitPrice.Screen
end
