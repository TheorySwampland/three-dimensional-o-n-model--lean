module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Descent
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! Every nonterminal gap has a trial beside a sparse exact record.
Backward construction from a terminal wall then bounds the information
between the inner cube and the outside of twice its radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open Filter MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (boxSum_pos)
open Critical
open Window
open Window.Ramp (Panel truth sites ball Gap ratio)
open Window.Ramp.Shell (Origin Auxiliary.gain Auxiliary.price Auxiliary.Plan Auxiliary.Splits)
open Window.Ramp.Budget Window.Ramp.Budget.Plan
open Window.Ramp.Budget.Plan.Scale (State)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {ν : State} {Q : ℝ}

/-- The sampled boxes add at most a fixed power to the sparse count. -/
theorem grid_thin {R : ℕ} {N : ℝ} (t : Grid ν R N) {c : Site} {D J : Finset Site}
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

theorem splits (o : Origin ν) (Q : ℝ) (hQ : 0 ≤ Q) : ∃ Z : ℝ, ∀ {R : ℕ} {c : Site}
    {Λ J : Finset Site} (σ : SpinConfiguration 2), 0 < R → move c (box (20*R)) ⊆ Λ →
    J ⊆ window c R → Thin J Q → Auxiliary.Splits (volumeLaw betaChi Λ 0 σ) (boxSum ν R)
      (window c R) (truth J) c R o.d Z := by
  classical
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp ((prepare Current.bounded_twist o.growth o.a o.mesh o.fine
    (Bridge.exponent (o.d.p+1) (5+1)) Q hQ (o.transits _)).and ((estimate o).and
      ((compares o.calibration o.d 5 zero_le_two).and (eventually_ge_atTop (450 + Q + 343)))))
  refine ⟨Z,?_⟩
  intro R c Λ J σ hR hΛ hJ hT G i hq he hz hr
  let N := ratio R i
  let X := boxSum ν R
  let V := window c R
  let μ := volumeLaw betaChi Λ 0 σ
  obtain ⟨hp,hs,hc,hN⟩ := hZ N hz
  obtain ⟨t,hm,hw,hb⟩ := hp (i := i) G hT rfl (o.a.bound he G.width_pos o.depth)
  have hn : 1 ≤ N := t.size.one
  have hx : 0 < X := boxSum_pos o.growth.free R
  have hW := region_window (J := J) t G
  have hP := gap_window G
  obtain ⟨h₁,h₂,h₃,_⟩ := t.size.clearance
  have hprice : Auxiliary.price μ X V (truth J) G (t.W G J) ≤ o.d.C * N^o.d.α := by
    refine (price o.finiteCover hR hΛ σ (union_subset hJ hP) h₁ h₂ hW
      fun x hx y hy => (t.distance G x hx y hy).trans_eq (dist_eq_norm x y).symm).trans ?_
    refine power_cost o.cost hn h₁ h₃ ?_
    rw [hm.clearance]
    push_cast
    linarith only [o.wide,o.a.pos]
  have hh := Ramp.Shell.submodular ((window_region hR hΛ σ) _ (Subset.refl _)).window X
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
      ((t.chosen G hw ω).trans Geometry.region_middle)))) hz (hs σ t G hR hΛ hJ hm hw hr)
  let p : Auxiliary.Plan μ X V (truth J) G o.d N (t.Ω (t.U G J)) :=
    ⟨t.law (t.U G J),t.W G J,fun _ => Y,t.A (t.U G J),Geometry.region_middle,fun _ => hY,
      t.chosen G hw,hprice,Integrable.of_finite,hy⟩
  refine ⟨t.Ω (t.U G J),inferInstance,p,fun L R' hL hR' hl hr' => ?_⟩
  have hj : (truth J).toLeft = J := by ext i; simp
  have h₀ : (truth J).toRight = ∅ := by ext i; simp [truth]
  have h4 : move c (box (4*R)) ⊆ Λ := (cube_mono (by omega)).trans hΛ
  have hpow (k : ℕ) (hk : k ≤ 96*(o.d.p+1)) : N^k / X ≤ N^(96*(o.d.p+1)) / boxSum ν R :=
    div_le_div_of_nonneg_right (pow_le_pow_right₀ hn hk) hx.le
  refine hc G he σ (T := 0) (truth J) hx (by rw [Ramp.sites_truth]; exact hJ) window_core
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

/-- Uniform cost of one large cube inside a finite volume. -/
theorem large (o : Origin ν) (Q : ℝ) (hQ : 0 ≤ Q) : ∃ (C : ℝ) (r₀ : ℕ), 0 ≤ C ∧
    ∀ {R : ℕ} {c : Site} {Λ J P T : Finset Site} (σ : SpinConfiguration 2), 0 < R → r₀ ≤ R →
      move c (box (20*R)) ⊆ Λ → J ⊆ window c R → Thin J Q → P ⊆ move c (box R) →
      T ⊆ window c R → Disjoint T (move c (box (2*R))) →
      cmi (Ramp.Shell.H (volumeLaw betaChi Λ 0 σ) (boxSum ν R) (window c R))
        (truth P) (truth J) (truth T) ≤ C := by
  obtain ⟨Z,hZ⟩ := splits o Q hQ
  let x := max o.d.H (max Z 1)
  have hx : 1 ≤ x := (le_max_right Z 1).trans (le_max_right _ _)
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hC := zero_le_one.trans o.d.constant
  refine ⟨o.d.C * (2*x) + o.d.limit x,⌈(2*x)^(4*o.d.p)⌉₊,by unfold Ramp.Rate.limit; positivity,?_⟩
  intro R c Λ J P T σ hR hr hΛ hJ hJ' hP hT hd
  have h₁ : ball c R 1 = move c (box R) := by simp [ball]
  have h₂ : ball c R 2 = move c (box (2*R)) := by
    unfold ball
    rw [show (2:ℝ) * R = ↑(2*R) by norm_cast, Nat.floor_natCast]
  let g : Gap c R ∅ := ⟨1,2,le_rfl,by norm_num,le_rfl,P,T,by rw [h₁]; exact hP,
    by rw [h₂]; exact hd,by simp,by simp⟩
  have hw : g.width = 1 := by norm_num [Gap.width,g]
  exact ((hZ σ hR hΛ hJ hJ').start (μ := ν) (window_region hR hΛ σ)
    (by rw [h₂]; exact (Ramp.neighbor_ball c (2*R)).trans (cube_mono (by omega)))
    (by rw [Ramp.sites_truth]; exact hJ) o.base (boxSum_pos o.growth.free R) hR le_rfl le_rfl g hT
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    (by rw [hw]; simp) (Nat.ceil_le.mp hr)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
end
