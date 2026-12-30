module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Corridor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each nonterminal gap has a panel trial with cost and error
independent of the temperature and the finite volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet

open Filter MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (boxSum)
open Critical Equator.Window
open Equator.Window.Ramp (Panel truth sites ball Gap ratio Ready)
open Equator.Window.Ramp.Shell (Auxiliary.gain Auxiliary.price Auxiliary.Plan Auxiliary.Splits)
open Equator.Window.Ramp.Budget
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Equator.Prior.Sheet (Thin cube_mono window window_core window_subset gap_window)
open Detect (Coupling Row coupling_pos)
open Detect.Window.Ramp.Budget.Plan (Grid)
open Detect.Window.Ramp.Shell (Origin)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {ν : State} {Q : ℝ}

/-- The sampled boxes add at most a fixed power to the sparse count. -/
theorem grid_thin {β : ℝ} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {c : Site} {D J : Finset Site}
    (G : Gap c R D) (hJ : Thin J Q) (hN : 450 + Q + 343 ≤ N) (ω : t.Ω (t.U G J)) :
    Thin (J ∪ t.A (t.U G J) ω) (N^5) := by
  have hQ := hJ.nonneg
  obtain ⟨S,he,hS⟩ := Geometry.count (m := 0) t.size.positive t.size.side_pos t.size.block_le
    t.ratio.le (by push_cast; linarith) (Geometry.core_cover G J t.w) ∅ (by simp) (t.V (t.U G J)) ω
  rw [biUnion_empty,empty_union] at he
  have he' : t.A (t.U G J) ω = S.biUnion rect := he
  have hA : Thin (t.A (t.U G J) ω) (450 * S.card) := by
    rw [he']
    exact Thin.rectangles S
  refine (hJ.union hA).mono ?_
  have h1 : 1 ≤ N^4 := one_le_pow₀ (by linarith)
  calc
    _ ≤ Q * N^4 + 450 * N^4 := add_le_add (le_mul_of_one_le_right hQ h1)
      (mul_le_mul_of_nonneg_left hS (by norm_num))
    _ = (450 + Q) * N^4 := by ring
    _ ≤ N * N^4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = N^5 := by ring

/-- In addition to the ordinary panel trial, keep its clearance from
the old record. This controls high moments of the information density. -/
def Available (μ : State) (X : ℝ) (U J : Finset Site) (c : Site) (r : ℕ) (o : Origin) (Z : ℝ) :=
  ∀ (g : Gap c r ∅) (n : ℕ), g.Q ⊆ U → Ready o.d r g.width (ratio r n) →
    Z ≤ ratio r n → ratio r n ^ (4*o.d.p) ≤ r →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (t : Auxiliary.Plan μ X U (truth J) g o.d (ratio r n) Ω),
        (∀ x ∈ t.W, ∀ y ∈ J ∪ g.P, 3 * (ratio r n ^ (-(4*o.a.β)) * r) ≤ dist x y) ∧
        ∀ L R : Panel, L.Fits g.left.band (ratio r n ^ (96*o.d.p)) →
          R.Fits g.right.band (ratio r n ^ (96*o.d.p)) → Disjoint (truth J) L.read →
          Disjoint (truth J) R.read → t.Compares L R

theorem Available.splits {X : ℝ} {U J : Finset Site} {c : Site} {r : ℕ} {o : Origin} {Z : ℝ}
    (h : Available ν X U J c r o Z) : Auxiliary.Splits ν X U (truth J) c r o.d Z := by
  intro g n hq he hz hr
  obtain ⟨Ω,hΩ,t,-,hc⟩ := h g n hq he hz hr
  exact ⟨Ω,hΩ,t,hc⟩

theorem base (o : Origin) (β : ℝ) [Coupling β] : 72 * |β| ≤ o.d.C := by
  refine le_trans ?_ o.base
  exact mul_le_mul_of_nonneg_left ((abs_of_pos (coupling_pos β)).trans_le
    ((Detect.coupling_le β).trans (le_abs_self _))) (by norm_num)

theorem available (htw : Current.BoundedTwist) (o : Origin) (Q : ℝ) (hQ : 0 ≤ Q) :
    ∃ Z : ℝ, ∀ (β : ℝ) (ν : State) [Coupling β], Row β ν → ∀ {R : ℕ} {c : Site}
    {Λ J : Finset Site} (σ : SpinConfiguration 2), (R:ℝ) * Thermal.m β ≤ 1 → 0 < R → move c (box (20*R)) ⊆ Λ →
    J ⊆ window c R → Thin J Q → Available (volumeLaw β Λ 0 σ) (boxSum ν R)
      (window c R) J c R o Z := by
  classical
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp ((prepare htw o
    (Bridge.exponent (o.d.p+1) (5+1)) Q hQ).and ((estimate htw o).and
      ((compares o.calibration o.d 5 zero_le_two).and (eventually_ge_atTop (450 + Q + 343)))))
  refine ⟨Z,?_⟩
  intro β ν _ hν R c Λ J σ hmass hR hΛ hJ hT G i hq he hz hr
  let N := ratio R i
  let X := boxSum ν R
  let V := window c R
  let μ := volumeLaw β Λ 0 σ
  obtain ⟨hp,hs,hc,hN⟩ := hZ N hz
  obtain ⟨t,hm,hw,hb⟩ := hp β ν hν (i := i) G hmass hT rfl (o.a.bound he G.width_pos o.depth)
  have hn : 1 ≤ N := t.size.one
  have hx : 0 < X := hν.boxSum_pos R
  have hW := region_window (J := J) t G
  have hP := gap_window G
  obtain ⟨h₁,h₂,h₃,_⟩ := t.size.clearance
  have hprice : Auxiliary.price μ X V (truth J) G (t.W G J) ≤ o.d.C * N^o.d.α := by
    refine (price (o.finiteCover β) hR hΛ σ (union_subset hJ hP) h₁ h₂ hW
      fun x hx y hy => (t.distance G x hx y hy).trans_eq (dist_eq_norm x y).symm).trans ?_
    have hc : o.D ≤ o.d.C := by
      have hf := Detect.Window.Ramp.Shell.Fisher.factor_pos (o.calibration β ν hν)
      exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hf.le)) o.old
    refine power_cost hc hn h₁ h₃ ?_
    rw [hm.clearance]
    push_cast
    linarith only [o.wide,o.a.pos]
  have hh := Detect.Window.Ramp.Shell.submodular ((window_region β hR hΛ σ) _ (Subset.refl _)).window X
  let F := Auxiliary.gain μ X V (truth J) G
  let z := o.d.C / (N^o.d.α)^2 * (1 + Auxiliary.price μ X V (truth J) G (t.W G J))
  have hz : 0 < z := by
    have h : 0 ≤ Auxiliary.price μ X V (truth J) G (t.W G J) :=
      hh.cmi_nonneg_of_disjoint (Ramp.truth_disjoint
        (G.middle_inner.mono_right Geometry.region_middle))
    have := o.d.constant
    unfold z
    positivity
  obtain ⟨Y,hY,hy⟩ := t.select o.d.degree he.two F (fun _ ω =>
    hh.cmi_nonneg_of_disjoint (Ramp.truth_disjoint (G.middle_inner.mono_right
      ((t.chosen G hw ω).trans Geometry.region_middle)))) hz (hs β ν hν σ t G hmass hR hΛ hJ hm hw hr)
  let p : Auxiliary.Plan μ X V (truth J) G o.d N (t.Ω (t.U G J)) :=
    ⟨t.law (t.U G J),t.W G J,fun _ => Y,t.A (t.U G J),Geometry.region_middle,fun _ => hY,
      t.chosen G hw,hprice,Integrable.of_finite,hy⟩
  refine ⟨t.Ω (t.U G J),inferInstance,p,?_,fun L R' hL hR' hl hr' => ?_⟩
  · intro x hx y hy
    rw [← hm.clearance]
    exact (t.distance G x hx y hy).trans_eq (dist_eq_norm x y).symm
  have hj : (truth J).toLeft = J := by ext i; simp
  have h₀ : (truth J).toRight = ∅ := by ext i; simp [truth]
  have h4 : move c (box (4*R)) ⊆ Λ := (cube_mono (by omega)).trans hΛ
  have hpow (k : ℕ) (hk : k ≤ 96*(o.d.p+1)) : N^k / X ≤ N^(96*(o.d.p+1)) / boxSum ν R :=
    div_le_div_of_nonneg_right (pow_le_pow_right₀ hn hk) hx.le
  refine hc β ν hν G hmass he σ (T := 0) (truth J) hx (by rw [Ramp.sites_truth]; exact hJ) window_core
    (window_subset hΛ) h4 ?_ ?_ (hpow _ (by omega)) p ?_ ?_ L R' hL hR' hl hr'
    (fun i => show Measurable fun _ => Y.weight i from measurable_const) (fun _ => (Set.to_countable _).measurableSet)
    (fun _ => (Set.to_countable _).measurableSet)
  · rw [h₀]
    exact ⟨by simp,by simp⟩
  · rw [zero_add]
    exact hpow _ (by omega)
  · intro ω
    rw [hj]
    exact grid_thin t G hT hN ω
  · rw [hj]
    exact hb Λ h4

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet
end
