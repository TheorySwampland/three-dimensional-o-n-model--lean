module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Splits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! One trial in the free state of the whole lattice beside a sparse
exact record, with the distance between the new panel and the record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open Filter MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi boxSum)
open Window
open Window.Ramp (Panel truth Gap Ready Rate Step Trial ratio)
open Window.Ramp.Shell (Origin)
open Window.Ramp.Budget Window.Ramp.Budget.Plan
open Window.Ramp.Budget.Plan.Scale (State)
open Stress.Fixed.Construction.Displacement.Report

variable {ν : State} {Q : ℝ}

/-- The trial region stays at a power of the ratio from the record. -/
def Away (J U : Finset Site) (h : ℝ) (R : ℕ) : Prop := ∀ x ∈ U, ∀ y ∈ J, h * R ≤ ‖x-y‖

/-- Trials for all gaps with a large ratio and all records with count Q. -/
def Trials (o : Origin ν) (Q Z : ℝ) : Prop := ∀ {R i : ℕ} {c : Site}
    {J : Finset Site} (g : Gap c R J), Thin J Q → Ready o.d R g.width (ratio R i) →
      Z ≤ ratio R i → ratio R i ^ (4*o.d.p) ≤ R → ∀ L R' : Panel,
      L.Fits g.left.band (ratio R i ^ (96*o.d.p)) → R'.Fits g.right.band (ratio R i ^ (96*o.d.p)) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω)
        (t : Trial g (Ramp.White.table o.growth.free (boxSum ν R)) L R' (ratio R i ^ o.d.p)
          (ratio R i ^ o.d.α) o.d.C Ω), Away J t.U (ratio R i ^ (-(4*o.a.β))) R

theorem trials (o : Origin ν) (Q : ℝ) (hQ : 0 ≤ Q) : ∃ Z : ℝ, Trials o Q Z := by
  classical
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp ((prepare Current.bounded_twist o.growth o.a o.mesh o.fine
    (Bridge.exponent o.d.p 5) Q hQ (o.transits _)).and (o.raw.and
      ((trial_mean o.calibration o.d 5 zero_le_two).and (eventually_ge_atTop (450 + Q + 343)))))
  refine ⟨Z,?_⟩
  intro R i c J g hT he hz hr L R' hL hR'
  let N := ratio R i
  let H := Ramp.White.table o.growth.free (boxSum ν R)
  obtain ⟨hp,hs,hc,hN⟩ := hZ N hz
  obtain ⟨t,hm,hw,hb⟩ := hp (i := i) g hT rfl (o.a.bound he g.width_pos o.depth)
  let W := t.W g J
  have hν := o.growth.free
  have hn : 1 ≤ N := t.size.one
  have hR : 0 < R := Nat.cast_pos.mp ((pow_pos (zero_lt_one.trans_le hn) _).trans_le he.radius)
  obtain ⟨h₁,h₂,h₃,_⟩ := t.size.clearance
  have hd (x) (hx : x ∈ W) (y) (hy : y ∈ J ∪ g.P) : N^(-(4*t.β)) * R ≤ ‖x-y‖ :=
    (le_mul_of_one_le_left (mul_nonneg h₁.le (Nat.cast_nonneg _))
      (by norm_num : (1:ℝ) ≤ 3)).trans (t.distance g x hx y hy)
  have hW : W ⊆ move c (box (4*R)) := (region_window t g).trans (cube_mono (by omega))
  have hf : Disjoint W J := by
    refine disjoint_left.mpr fun x hx hj => ?_
    have h := hd x hx x (mem_union_left _ hj)
    rw [sub_self,norm_zero] at h
    exact h.not_gt (mul_pos h₁ (Nat.cast_pos.mpr hR))
  obtain ⟨s⟩ := o.cover.at_scale o.cost hR hn h₁ h₂ h₃ (by
    rw [hm.clearance]
    push_cast
    linarith only [o.wide,o.a.pos]) hW hd
  have hC := zero_le_one.trans o.d.constant
  have ht := s.event hν (by positivity) hf.symm
  have hx : 0 ≤ Layer.cmi ν J g.P W := by
    rw [← H.exact_cost]
    exact H.ssa.cmi_nonneg_of_disjoint
      (Ramp.truth_disjoint (g.middle_inner.mono_right Geometry.region_middle))
  let z := o.d.C / (N^o.d.α)^2 * (1 + Layer.cmi ν J g.P W)
  have hz' : 0 < z := by
    have := o.d.constant
    unfold z
    positivity
  obtain ⟨Y,hY,hy⟩ := t.select o.d.degree he.two (g.gain H) (fun _ ω =>
    H.ssa.cmi_nonneg_of_disjoint (Ramp.truth_disjoint (g.middle_inner.mono_right
      ((t.chosen g hw ω).trans Geometry.region_middle)))) hz' (hs t g hm hw hr ht)
  have hi : Integrable (fun ω => g.cross H L R' Y (t.A (t.U g J) ω)) (t.law (t.U g J)).toMeasure :=
    Integrable.of_finite
  refine ⟨t.Ω (t.U g J),inferInstance,⟨t.law (t.U g J),W,fun _ => Y,t.A (t.U g J),
    Geometry.region_middle,hf,fun _ => hY,t.chosen g hw,s.budget hν,Integrable.of_finite,hi,hy,
    hc g he hL hR' (t.law (t.U g J)) (fun _ => Y) (t.A (t.U g J)) Geometry.region_middle
      (fun _ => hY) (t.chosen g hw) (grid_thin t g hT hN)
      ((eventually_ge_atTop (move c (box (4*R)))).mono hb).frequently hi⟩,?_⟩
  intro x hx y hy
  rw [← hm.clearance]
  exact hd x hx y (mem_union_left _ hy)

/-- Selection of a single panel which keeps its support. -/
theorem select {c : Site} {r : ℕ} {J : Finset Site} {g : Gap c r J} {T : Ramp.Table ν}
    {L R : Panel} {M D C : ℝ} {Ω : Type} [MeasurableSpace Ω] (t : Trial g T L R M D C Ω)
    (hc : 1 ≤ C) (hd : 1 ≤ D) (hl : L.support ⊆ g.left.band) (hr : R.support ⊆ g.right.band) :
    ∃ Y : Panel, Y.Fits t.U M ∧
      g.error T Y ≤ g.left.error T L + g.right.error T R + 3 * C^2 / D := by
  have hb := (T.chain g.P t.free).trans t.budget
  obtain ⟨x,hx⟩ := exists_le_integral (t.first.add t.second)
  simp only [Pi.add_apply] at hx
  rw [integral_add t.first t.second] at hx
  refine ⟨t.Y x,t.support x,?_⟩
  apply (g.splice T hl hr ((t.support x).1.trans t.inner) ((t.plan x).trans t.inner)).trans
  exact add_le_add le_rfl (hx.trans ((add_le_add t.design t.bridge).trans
    (Ramp.budget_le hc hd hb)))

theorem Trials.step {o : Origin ν} {Z : ℝ} (h : Trials o Q Z) {R : ℕ} {c : Site}
    {J : Finset Site} (hJ : Thin J Q) :
    Step (raise o.d Z) (Ramp.White.table o.growth.free (boxSum ν R)) c R J := by
  intro g i he hr L R' hL hR'
  obtain ⟨Ω,inst,t,_⟩ := h g hJ ⟨(le_max_left _ _).trans he.large,he.radius,he.width⟩
    ((le_max_right _ _).trans he.large) hr L R' hL hR'
  exact ⟨Ω,inst,⟨t⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
end
