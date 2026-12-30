module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Splits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Trial
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Average
import Mathlib.Tactic.Linarith

/-! A panel in the middle of a gap can be kept away from all
previously pinned spins. The two child errors are paid at the next
scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet

open Filter MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (boxSum)
open Critical Equator Equator.Window
open Window.Ramp (Panel truth sites ball Gap Ready ratio)
open Window.Ramp.Shell (fresh fresh_fits fresh_read fresh_union Auxiliary.Plan Auxiliary.error)
open Window.Ramp.Budget.Plan.Scale (State)
open Equator.Prior.Sheet (Thin window window_core cube_mono Relayed)
open Detect (Coupling Row)
open Detect.Window.Ramp.Shell (Origin)

/-- Select one panel and keep the region where it is read. -/
theorem pick {β : ℝ} {μ : State} {X : ℝ} {U : Finset Site} {D : Finset Window.Ramp.Label} {c : Site} {r : ℕ}
    {g : Gap c r ∅} {d : Window.Ramp.Rate} {N : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {L R : Panel} (t : Auxiliary.Plan μ X U D g d N Ω) (hν : ResamplesWindow β U μ)
    (he : t.Compares L R) (hm : 1 ≤ N^d.α)
    (hl : L.support ⊆ g.left.band) (hr : R.support ⊆ g.right.band) :
    ∃ Y : Panel, Y.Fits t.W (N^d.p) ∧ Auxiliary.error μ X U D g Y ≤
      Auxiliary.error μ X U D g.left L + Auxiliary.error μ X U D g.right R +
        3 * d.C^2 / N^d.α := by
  obtain ⟨x,hx⟩ := exists_le_integral (t.finite.add he.1)
  simp only [Pi.add_apply] at hx
  rw [integral_add t.finite he.1] at hx
  refine ⟨t.Y x,t.support x,?_⟩
  apply (Detect.Window.Ramp.Shell.Auxiliary.splice hν hl hr ((t.support x).1.trans t.inner)
    ((t.plan x).trans t.inner)).trans
  exact add_le_add le_rfl (hx.trans ((add_le_add t.design he.2).trans
    (Window.Ramp.budget_le d.constant hm t.budget)))

theorem relayed (htw : Current.BoundedTwist) (o : Origin) (Q : ℝ) (hQ : 0 ≤ Q) : ∃ Z : ℝ,
    ∀ (β : ℝ) (ν : State) [Coupling β], Row β ν → ∀ {R i : ℕ} {c : Site}
    {Λ J : Finset Site} (σ : SpinConfiguration 2), (R:ℝ) * Thermal.m β ≤ 1 → 0 < R → move c (box (20*R)) ⊆ Λ →
    J ⊆ window c R → Thin J Q → ∀ G : Gap c R ∅, G.Q ⊆ window c R →
      Ready o.d R G.width (ratio R i) → Z ≤ ratio R i → ratio R i ^ (4*o.d.p) ≤ R →
      Nonempty (Relayed (volumeLaw β Λ 0 σ) (boxSum ν R) (window c R) J G
        (ratio R i ^ (-(4*o.a.β))) (ratio R i ^ o.d.p) (o.d.limit (ratio R i))) := by
  classical
  obtain ⟨Z₀,hZ₀⟩ := available htw o Q hQ
  refine ⟨Z₀,?_⟩
  intro β ν _ hν R i c Λ J σ hmass hR hΛ hJ hT G hq he hz₀ hr
  let N := ratio R i
  let X := boxSum ν R
  let V := window c R
  let μ := volumeLaw β Λ 0 σ
  have h := hZ₀ β ν hν σ hmass hR hΛ hJ hT
  have hs₀ := h.splits
  obtain ⟨Ω,hΩ,p,hd,hc⟩ := h G i hq he hz₀ hr
  have hn : 1 ≤ N := by linarith only [he.two]
  have hx : 0 < X := hν.boxSum_pos R
  have hV := window_region β hR hΛ σ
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
  obtain ⟨L,hL,el,_⟩ := Detect.Window.Ramp.Shell.Auxiliary.Splits.panel hs₀ (μ := ν) hV hnb hst (base o β) hx hR le_rfl le_rfl m G.left hq' hz₂
    (by rw [G.left_width]; exact hg)
  obtain ⟨R',hR',er,_⟩ := Detect.Window.Ramp.Shell.Auxiliary.Splits.panel hs₀ (μ := ν) hV hnb hst (base o β) hx hR le_rfl le_rfl m G.right hq hz₂
    (by rw [G.right_width]; exact hg)
  have hc' : p.Compares (fresh L (truth J)) (fresh R' (truth J)) := by
    refine hc _ _ (fresh_fits (Ramp.Panel.relax hL (he.cap hl hu)) _)
      (fresh_fits (Ramp.Panel.relax hR' (he.cap hl hu)) _)
      (by rw [fresh_read]; exact disjoint_sdiff) (by rw [fresh_read]; exact disjoint_sdiff)
  obtain ⟨Y',hY',ey⟩ := pick p (hV _ (Subset.refl _)).window hc'
    (by linarith [he.power]) (fresh_fits hL _).1 (fresh_fits hR' _).1
  simp only [Auxiliary.error,fresh_union] at ey
  exact ⟨⟨p.W,Y',p.inner,hY',hd,
    ey.trans ((add_le_add (add_le_add el er) le_rfl).trans (he.join hl))⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet
end
