module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Growth.Panel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The translated windows meet after adding bounded nonnegative increments. The same estimate controls a change of time at a fixed center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p₀ ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}

open Equator.Quiet.Profile.Transport
open Source.Representation
open Source.Lattice (siteAt)
open Equator.Quiet.Profile.Insertion (expense)
open StatisticalMechanics
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one cut_zero)
open Source
open Source.Representation.Wall (width δ μ span)
variable {s : Schedule F.ν B} {n m k : ℕ} {E J η : ℝ}
open Pressure (Ratio Small Power)
open Source.Expansion (affine_blank)
variable {θ : ℝ}
open Source.Insertion (drift)
variable {V A₀ σ T : ℝ} {w : Window} {c c' : Point 2}

namespace Panel

variable (p : Panel F w s n m k a q t C J E K D M L H V U A)
include p

theorem ready (hl : LocalSource F w b σ c (B-1) V U) :
    Base s (field F w b σ c) ∧ Counts F s w.u a D (length b σ c) :=
  ⟨p.local_source hl.1 hl.2.1,p.counts _ hl.2.2.1⟩

theorem compare (h : Data F w σ T E (B-1) V U)
    (hb : b ∈ Icc (0:ℝ) T) (hc : ‖c‖ ≤ E) (hd : d ∈ Icc (0:ℝ) T) (hc' : ‖c'‖ ≤ E) :
    let r := (|b-d|+‖c-c'‖)^(1/2:ℝ)
    |one F w b σ c - one F w d σ c'| ≤ A*a*r ∧
    ∀ x, x ≠ 0 → ‖x‖ ≤ 2*E →
      |point F w b σ c x - point F w d σ c' x| ≤ A*a*shape w.u x*r := by
  intro r
  have hi := h.local_bound _ hb _ hc
  have hj := h.local_bound _ hd _ hc'
  obtain ⟨hf,hf'⟩ := p.ready hi
  obtain ⟨hg,hg'⟩ := p.ready hj
  obtain ⟨he,hl⟩ := h.change _ hb _ hc _ hd _ hc'
  have hv := p.calibration hi.2.2.1 hj.2.2.1 hl
  have hh := p.control
  have hr : 0 ≤ r := by unfold r; positivity
  have ha := hh.station.slice.size
  refine ⟨(hh.compare_left hf hg hf' hg' p.scale hv he).trans
    (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right p.expense.left_change ha.le) hr)),fun x hx hy => ?_⟩
  have h₁ := p.scale
  have h₂ := hh.unit
  have h₃ := s.field
  have h₄ : 0 ≤ jointCost B H U := by unfold jointCost; positivity
  have h₅ := hh.station.pos
  have h₆ : 0 ≤ shape w.u x := by unfold shape; positivity
  refine (hh.compare_joint hf hg hf' hg' h₁ hv he hx).trans ?_
  change jointCost B H U*a*weight w.u x*(U*r) ≤ _
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (weight_le h₅ p.large hx hy) (by positivity :
      0 ≤ jointCost B H U*a)) (mul_nonneg h₁ hr)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p.expense.joint_change ha.le)
      h₆) hr)

theorem bounds (h : Data F w σ T E (B-1) V U)
    (hb : b ∈ Icc (0:ℝ) T) : Bound F w b σ E (A*a) := by
  have hh := p.control
  have ha := hh.station.slice.size
  have hu := hh.station.pos
  have h₁ := hh.unit
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro c hc
    obtain ⟨hf,hf'⟩ := p.ready (h.local_bound _ hb _ hc)
    exact (hh.actual_one hf.positive (Control.at_zero hf) hf').trans
      (mul_le_mul_of_nonneg_right p.expense.left ha.le)
  · intro c hc d hd
    simpa only [sub_self,abs_zero,zero_add] using (p.compare h hb hc hb hd).1
  · intro c hc x hx hy
    obtain ⟨hf,hf'⟩ := p.ready (h.local_bound _ hb _ hc)
    refine (hh.actual_joint hf.positive (Control.at_zero hf) hf' hx).trans
      ((mul_le_mul_of_nonneg_left (weight_le hu p.large hx hy)
        (show 0 ≤ 2*H^2*a by positivity)).trans ?_)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right p.expense.sensor ha.le) (by unfold shape; positivity))
  · intro c hc d hd x hx hy
    simpa only [sub_self,abs_zero,zero_add] using (p.compare h hb hc hb hd).2 x hx hy
  intro x hx
  obtain ⟨hf,hf'⟩ := p.ready (h.local_bound _ hb 0 (by
    rw [norm_zero]; exact zero_le_one.trans p.large))
  refine (hh.actual_joint hf.positive (Control.at_zero hf) hf'
    (norm_pos_iff.mp (zero_lt_one.trans_le hx))).trans
    ((mul_le_mul_of_nonneg_left (weight_small hu hx)
      (show 0 ≤ 2*H^2*a by positivity)).trans ?_)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right p.expense.far ha.le)

theorem times (h : Data F w σ T E (B-1) V U)
    (hb : b ∈ Icc (0:ℝ) T) (hd : d ∈ Icc (0:ℝ) T) : Time F w b d σ E (A*a) := by
  refine ⟨fun c hc => ?_,fun c hc x hx hy => ?_⟩
  · simpa only [sub_self,norm_zero,add_zero] using (p.compare h hb hc hd hc).1
  simpa only [sub_self,norm_zero,add_zero] using (p.compare h hb hc hd hc).2 x hx hy

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
