module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Splits
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! A panel between two cubes in a finite volume, with small error,
bounded precision, and support in a region at a known distance from the
record and from the inner spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open Filter MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (boxSum_pos)
open Critical
open Window
open Window.Ramp (Panel truth sites ball Gap Ready ratio)
open Window.Ramp.Shell (Origin fresh fresh_fits fresh_read fresh_union Auxiliary.gain
  Auxiliary.price Auxiliary.Plan Auxiliary.error)
open Window.Ramp.Budget Window.Ramp.Budget.Plan
open Window.Ramp.Budget.Plan.Scale (State)

variable {ν : State} {Q : ℝ}

/-- Select one panel and keep the region where it is read. -/
theorem pick {μ : State} {X : ℝ} {U : Finset Site} {D : Finset Window.Ramp.Label} {c : Site} {r : ℕ}
    {g : Gap c r ∅} {d : Window.Ramp.Rate} {N : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {L R : Panel} (t : Auxiliary.Plan μ X U D g d N Ω) (hν : ResamplesWindow betaChi U μ)
    (he : t.Compares L R) (hm : 1 ≤ N^d.α)
    (hl : L.support ⊆ g.left.band) (hr : R.support ⊆ g.right.band) :
    ∃ Y : Panel, Y.Fits t.W (N^d.p) ∧ Auxiliary.error μ X U D g Y ≤
      Auxiliary.error μ X U D g.left L + Auxiliary.error μ X U D g.right R +
        3 * d.C^2 / N^d.α := by
  obtain ⟨x,hx⟩ := exists_le_integral (t.finite.add he.1)
  simp only [Pi.add_apply] at hx
  rw [integral_add t.finite he.1] at hx
  refine ⟨t.Y x,t.support x,?_⟩
  apply (Window.Ramp.Shell.Auxiliary.splice hν hl hr ((t.support x).1.trans t.inner)
    ((t.plan x).trans t.inner)).trans
  exact add_le_add le_rfl (hx.trans ((add_le_add t.design he.2).trans
    (Window.Ramp.budget_le d.constant hm t.budget)))

/-- A panel on a region W which is far from the record. -/
structure Relayed (μ : State) (X : ℝ) (V J : Finset Site) {c : Site} {R : ℕ} (G : Gap c R ∅)
    (h M ε : ℝ) where
  W : Finset Site
  Y : Panel
  inside : W ⊆ G.middle
  fits : Y.Fits W M
  away : ∀ x ∈ W, ∀ y ∈ J ∪ G.P, 3 * (h*R) ≤ dist x y
  error : Auxiliary.error μ X V (truth J) G Y ≤ ε

theorem relayed (o : Origin ν) (Q : ℝ) (hQ : 0 ≤ Q) : ∃ Z : ℝ, ∀ {R i : ℕ} {c : Site}
    {Λ J : Finset Site} (σ : SpinConfiguration 2), 0 < R → move c (box (20*R)) ⊆ Λ →
    J ⊆ window c R → Thin J Q → ∀ G : Gap c R ∅, G.Q ⊆ window c R →
      Ready o.d R G.width (ratio R i) → Z ≤ ratio R i → ratio R i ^ (4*o.d.p) ≤ R →
      Nonempty (Relayed (volumeLaw betaChi Λ 0 σ) (boxSum ν R) (window c R) J G
        (ratio R i ^ (-(4*o.a.β))) (ratio R i ^ o.d.p) (o.d.limit (ratio R i))) := by
  classical
  obtain ⟨Z₀,hZ₀⟩ := splits o Q hQ
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp ((prepare Current.bounded_twist o.growth o.a o.mesh o.fine
    (Bridge.exponent (o.d.p+1) (5+1)) Q hQ (o.transits _)).and ((estimate o).and
      ((compares o.calibration o.d 5 zero_le_two).and (eventually_ge_atTop (450 + Q + 343)))))
  refine ⟨max Z₀ Z,?_⟩
  intro R i c Λ J σ hR hΛ hJ hT G hq he hz hr
  let N := ratio R i
  let X := boxSum ν R
  let V := window c R
  let μ := volumeLaw betaChi Λ 0 σ
  have hs₀ := hZ₀ σ hR hΛ hJ hT
  have hz₀ : Z₀ ≤ N := (le_max_left _ _).trans hz
  obtain ⟨hp,hs,hc,hN⟩ := hZ N ((le_max_right _ _).trans hz)
  obtain ⟨t,hm,hw,hb⟩ := hp (i := i) G hT rfl (o.a.bound he G.width_pos o.depth)
  have hn : 1 ≤ N := t.size.one
  have hx : 0 < X := boxSum_pos o.growth.free R
  have hW := region_window (J := J) t G
  have hP := gap_window G
  have hν := window_region hR hΛ σ
  obtain ⟨h₁,h₂,h₃,_⟩ := t.size.clearance
  have hd (x) (hx : x ∈ t.W G J) (y) (hy : y ∈ J ∪ G.P) :
      3 * (N^(-(4*t.β)) * R) ≤ dist x y :=
    (t.distance G x hx y hy).trans_eq (dist_eq_norm x y).symm
  have hprice : Auxiliary.price μ X V (truth J) G (t.W G J) ≤ o.d.C * N^o.d.α := by
    refine (price o.finiteCover hR hΛ σ (union_subset hJ hP) h₁ h₂ hW hd).trans ?_
    refine power_cost o.cost hn h₁ h₃ ?_
    rw [hm.clearance]
    push_cast
    linarith only [o.wide,o.a.pos]
  have hh := Ramp.Shell.submodular (hν _ (Subset.refl _)).window X
  let F := Auxiliary.gain μ X V (truth J) G
  let z := o.d.C / (N^o.d.α)^2 * (1 + Auxiliary.price μ X V (truth J) G (t.W G J))
  have hz' : 0 < z := by
    have h : 0 ≤ Auxiliary.price μ X V (truth J) G (t.W G J) :=
      hh.cmi_nonneg_of_disjoint (Ramp.truth_disjoint
        (G.middle_inner.mono_right Geometry.region_middle))
    have := o.d.constant
    unfold z
    positivity
  obtain ⟨Y,hY,hy⟩ := t.select o.d.degree he.two F (fun _ ω =>
    hh.cmi_nonneg_of_disjoint (Ramp.truth_disjoint (G.middle_inner.mono_right
      ((t.chosen G hw ω).trans Geometry.region_middle)))) hz' (hs σ t G hR hΛ hJ hm hw hr)
  let p : Auxiliary.Plan μ X V (truth J) G o.d N (t.Ω (t.U G J)) :=
    ⟨t.law (t.U G J),t.W G J,fun _ => Y,t.A (t.U G J),Geometry.region_middle,fun _ => hY,
      t.chosen G hw,hprice,Integrable.of_finite,hy⟩
  have hj : (truth J).toLeft = J := by ext i; simp
  have h₀ : (truth J).toRight = ∅ := by ext i; simp [truth]
  have h4 : move c (box (4*R)) ⊆ Λ := (cube_mono (by omega)).trans hΛ
  have hpow (k : ℕ) (hk : k ≤ 96*(o.d.p+1)) : N^k / X ≤ N^(96*(o.d.p+1)) / boxSum ν R :=
    div_le_div_of_nonneg_right (pow_le_pow_right₀ hn hk) hx.le
  obtain ⟨m,_,hl,hu⟩ := he.child hr
  have hg := he.next G.width_pos hl hu hr
  have hb₂ : ball c R 2 = move c (box (2*R)) := by
    unfold ball
    rw [show (2:ℝ) * R = ↑(2*R) by norm_cast, Nat.floor_natCast]
  have hball : ball c R 2 ⊆ V := by rw [hb₂]; exact window_core
  have hnb : neighborhood (ball c R 2) ⊆ V := by
    rw [hb₂]
    exact (Ramp.neighbor_ball c (2*R)).trans (cube_mono (by omega))
  have hz₂ : Z₀ ≤ ratio R m := hz₀.trans ((le_self_pow₀ hn (by decide : (2:ℕ) ≠ 0)).trans hl)
  have hq' : G.left.Q ⊆ V :=
    union_subset hq (sdiff_subset.trans (sdiff_subset.trans ((Ramp.ball_mono G.two).trans hball)))
  have hst : sites (truth J) ⊆ V := by rw [Ramp.sites_truth]; exact hJ
  obtain ⟨L,hL,el,_⟩ := hs₀.panel (μ := ν) hν hnb hst o.base hx hR le_rfl le_rfl m G.left hq' hz₂
    (by rw [G.left_width]; exact hg)
  obtain ⟨R',hR',er,_⟩ := hs₀.panel (μ := ν) hν hnb hst o.base hx hR le_rfl le_rfl m G.right hq hz₂
    (by rw [G.right_width]; exact hg)
  have hc' : p.Compares (fresh L (truth J)) (fresh R' (truth J)) := by
    refine hc G he σ (T := 0) (truth J) hx hst window_core
      (window_subset hΛ) h4 ?_ ?_ (hpow _ (by omega)) p ?_ ?_ _ _
      (fresh_fits (Ramp.Panel.relax hL (he.cap hl hu)) _)
      (fresh_fits (Ramp.Panel.relax hR' (he.cap hl hu)) _)
      (by rw [fresh_read]; exact disjoint_sdiff) (by rw [fresh_read]; exact disjoint_sdiff)
      (fun i => show Measurable fun _ => Y.weight i from measurable_const)
      (fun _ => (Set.to_countable _).measurableSet) (fun _ => (Set.to_countable _).measurableSet)
    · rw [h₀]
      exact ⟨by simp,by simp⟩
    · rw [zero_add]
      exact hpow _ (by omega)
    · intro ω
      rw [hj]
      exact grid_thin t G hT hN ω
    · rw [hj]
      exact hb Λ h4
  obtain ⟨Y',hY',ey⟩ := pick p (hν _ (Subset.refl _)).window hc'
    (by linarith [he.power]) (fresh_fits hL _).1 (fresh_fits hR' _).1
  simp only [Auxiliary.error,fresh_union] at ey
  rw [hm.clearance] at hd
  exact ⟨⟨t.W G J,Y',Geometry.region_middle,hY',hd,
    ey.trans ((add_le_add (add_le_add el er) le_rfl).trans (he.join hl))⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
end
