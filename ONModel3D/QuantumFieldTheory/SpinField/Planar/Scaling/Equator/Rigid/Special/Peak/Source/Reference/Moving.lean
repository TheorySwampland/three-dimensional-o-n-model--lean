module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Compact
import Mathlib.Tactic.Linarith

/-! Deleting the two magnetic balls makes the quotient continuous
under changes of both centers and integration cells. At a collision
the deleted density eventually vanishes on the actual lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

open Mixed (Symbol Table)
open Cloud (time to_integer)
open Stress.Fixed.Construction.Response (mesh)
open Peak.Wall (terminal)
open Equator.Quiet.Profile (amp amp_pos level width bump)
open Frame (traceWord)
open Selection.Observation.Estimate.Single (spin)

variable {F : ℕ → Frame} {a : ℕ → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {u : Ultrafilter ℕ} {v : ℕ → ℝ} {s b h R : ℝ}

open Source.Lattice (siteAt Varying)
open Equator.Quiet.Profile.Insertion (cut_smooth cut_one cut_zero)
open Equator.Quiet.Profile (bump_smooth bump_support)
variable (A : Table u ν (time F) (reading F a))
    (hF : ∀ i, (F i).ν = ν) (ht : Tendsto (time F) u atTop)
    (hν : IsFreeBoundaryState betaChi ν)
    (hu : (u : Filter ℕ) ≤ atTop)

def gates (h : ℝ) (y x : Point 2) := 1 - cut h x - cut h (x-y)

def integrand {t : ℕ → ℝ} {X : ℕ → Observable} (A : Table u ν t X) (R h s b : ℝ) (x : Point 2) :=
  cut R x * gates h (leg s b) x * kernel A s b x

def localValue {t : ℕ → ℝ} {X : ℕ → Observable} (A : Table u ν t X) (R h s b : ℝ) := ∫ x, integrand A R h s b x

theorem gates_zero (hh : 0 < h) {y x : Point 2} (hy : 4*h < ‖y‖) (he : x = 0 ∨ x = y) :
    gates h y x = 0 := by
  have hm : cut h 0 = 1 := cut_one hh (by simpa using hh.le)
  rcases he with rfl|rfl
  · rw [gates, hm, zero_sub, cut_zero hh (by rw [norm_neg]; exact hy.le), sub_self, sub_zero]
  rw [gates, cut_zero hh hy.le, sub_self, hm, sub_zero, sub_self]

theorem gates_moving (hh : 0 < h) {y x : Point 2} {w z : ℕ → Point 2}
    (hy : 4*h < ‖y‖) (he : x = 0 ∨ x = y)
    (hw : Tendsto w u (𝓝 y)) (hz : Tendsto z u (𝓝 x)) :
    ∀ᶠ i in u, gates h (w i) (z i) = 0 := by
  rcases he with hx | hx
  · subst x
    have h₁ := hz.norm.eventually_le_const (by simpa using hh : ‖(0:Point 2)‖ < h)
    have h₂ := (hz.sub hw).norm.eventually_const_le (by simpa using hy : 4*h < ‖0-y‖)
    filter_upwards [h₁,h₂] with i ha hb
    rw [gates, cut_one hh ha, cut_zero hh hb, sub_self, sub_zero]
  subst x
  have h₁ := hz.norm.eventually_const_le hy
  have h₂ := (hz.sub hw).norm.eventually_le_const (by simpa using hh : ‖y-y‖ < h)
  filter_upwards [h₁,h₂] with i ha hb
  rw [gates, cut_zero hh ha, cut_one hh hb, sub_zero, sub_self]

theorem leg_separated (hb : |b| ≤ 1) (hr : 4*h < exp (s-1)) : 4*h < ‖leg s b‖ := by
  rw [leg_norm]
  exact hr.trans_le (exp_le_exp.mpr (sub_le_sub_left (abs_le.mp hb).2 _))

include hF ht hν

theorem moving (hh : 0 < h) (hr : 4*h < exp (s-1)) (R : ℝ) (hb : |b| ≤ 1)
    (hv : Tendsto v u (𝓝 b)) {z : ℕ → Site} {x : Point 2}
    (hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 x)) :
    Tendsto (fun i => density (F i) R h ((F i).tracePoint s (v i)) (z i) / a i)
      u (𝓝 (integrand A R h s b x)) := by
  have hw := leg_limit ht s hv
  by_cases he : x = 0 ∨ x = leg s b
  · have hyp := leg_separated hb hr
    rw [integrand, gates_zero hh hyp he, mul_zero, zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [gates_moving hh hyp he hw hz] with i hi
    change mask (F i) h ((F i).tracePoint s (v i)) (z i) = 0 at hi
    rw [density, hi, mul_zero, zero_mul, zero_div]
  rw [not_or] at he
  have hg := ((cut_smooth h).continuous.continuousAt.tendsto.comp hz).const_sub 1
  have hg' := hg.sub ((cut_smooth h).continuous.continuousAt.tendsto.comp (hz.sub hw))
  have hh' := ((cut_smooth R).continuous.continuousAt.tendsto.comp hz).mul hg'
  refine (hh'.mul (term_limit A hF ht hν s hb hv hz he.1 he.2)).congr fun i => ?_
  rw [density, mul_div_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
