module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Focus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the matched interpolation exponents without changing the sampling scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

variable {γ Z T N Q P : ℝ}


theorem portion_mem (hc : 1 ≤ C) (hb : β ∈ Ioc (0:ℝ) (1/2)) :
    portion C β ∈ Ioc (0:ℝ) 1 := by
  have h : Scale 1 C 0 β 1 1 0 0 :=
    ⟨le_rfl,hc,by norm_num,hb,⟨one_pos,le_rfl⟩,le_rfl⟩
  exact ⟨h.fraction.1,h.fraction.2.1⟩

theorem Ready.double (h : Ready F S w M a q p D l m e A E X K C α β n)
    (hv : Bridge S n α (portion C β) Z) (hz : 1 ≤ Z) (hf : Focus P) (hp : 1 ≤ P)
    (u : Range 1 ρ L c x m) (s : Shape 1 ρ L c ω) (hg : Test 1 x g)
    (hj : Suitable F 1 c J) (i : Fin 3) :
    Two (β/2) (1000*C) (common P (Chart.tariff A) Z K) ρ L c x
      (value F w a ω g J i) := by
  have ht := Chart.tariff_pos h.optics.price.1
  have hk := h.base.trans h.large
  have d : Scale K C p β ρ L c x :=
    ⟨hk,h.cost,h.small,h.holder,u.unit,u.size⟩
  rcases le_total (depth x) (gate K C L c) with hx | hx
  · have hb := d.center_price (zero_le_one.trans hp) ht.le (zero_le_one.trans hz) hx
      (h.unsigned u s hv hz hf hg hj i)
    have hn : 0 ≤ inward P (Chart.tariff A) Z K := by unfold inward; positivity
    exact (d.inward_price hn hx hb).mono u.unit.1 u.size (by positivity)
      le_rfl le_rfl (le_max_left ..)
  · have hb := d.remote_price (zero_le_one.trans hp) ht.le (zero_le_one.trans hz) hx
      (h.distant u s hv hz hf hg hj i (d.cutoff.trans hx))
    have hn : 0 ≤ outward P (Chart.tariff A) Z K := by unfold outward; positivity
    exact (d.outward_price hn hx hb).mono u.unit.1 u.size hn le_rfl le_rfl (le_max_right ..)

end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
