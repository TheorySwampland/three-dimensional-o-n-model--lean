module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Limit.Information
import Mathlib.Tactic.Linarith

/-! Pass the true-pin covariance estimate to the critical free
state. Both reports and the finite exact layer are fixed before
enlarging the ambient volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Finset Filter UniqueCFT.Entropy
open NonGaussian (betaChi boxSum twoPoint)
open NonGaussian.Threshold (betaChi_pos boxSum_pos axial boxDensity)
open Equator.Window Equator.Window.Ramp
open Equator.Window.Bridge (Layout panel panel_price panel_sq panel_nonneg miss)
open Equator.Window.Prediction (magnetic magnetic_pos magnetic_sq)
open Thermal.Infrared.Panel.White.Bridge.Limit (empty)

variable {Λ J P Q U : Finset Site} {L R : Panel} {M d β : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ}
    {f g : Ramp.Channel.Field → ℝ}

open Equator.Arm.Opening.Guard.Hole (mem_cube)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Topology

private theorem off_layer {x z : Site} (hs : 1 ≤ s) (hz : z 0 = 0)
    (hx : 8*(s:ℤ) ≤ x 0 ∨ x 0 ≤ -8*(s:ℤ)) : z ∉ move x (box s) := by
  intro he
  have h := (box_mem_iff _ _).mp (mem_cube.mp he) 0
  rw [Pi.sub_apply] at h
  omega

private theorem settled (hν : IsFreeBoundaryState betaChi ν) (X : ℝ)
    (A D B : Finset Label) (h : 2*cmi (White.H ν X) A D B < d^2) :
    ∀ᶠ Λ : Finset Site in atTop,
      2*cmi (White.H (volumeLaw betaChi Λ 0 XY.aligned) X) A D B ≤ d^2 :=
  ((((tendsto_free_cmi hν X A D B).const_mul 2).eventually
    (gt_mem_nhds h))).mono fun _ hh => le_of_lt hh

theorem passage (hν : IsFreeBoundaryState betaChi ν) (hβ : β ∈ Set.Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {s : ℕ} {J P Q : Finset Site} {L R : Panel} {M d E : ℝ},
      1 ≤ s → (∀ z ∈ J, z 0 = 0) →
      (∀ x ∈ P, 400*(s:ℤ) ≤ x 0) → (∀ y ∈ Q, y 0 ≤ -400*(s:ℤ)) →
      1 ≤ M → L.Fits L.support M → R.Fits R.support M →
      (∀ x ∈ L.support, 8*(s:ℤ) ≤ x 0) → (∀ y ∈ R.support, y 0 ≤ -8*(s:ℤ)) →
      (∀ x ∈ L.support, ∀ z ∈ P, z ∉ move x (box s)) →
      (∀ y ∈ R.support, ∀ z ∈ Q, z ∉ move y (box s)) →
      0 < d →
      2*cmi (White.H ν (boxSum ν s)) (truth Q) (truth J ∪ L.read) (truth P) < d^2 →
      2*cmi (White.H ν (boxSum ν s)) (truth L.support) (truth J ∪ R.read) (truth Q) < d^2 →
      (∀ᶠ Λ : Finset Site in atTop,
        4*(M/boxSum ν s)^2 * factor ν K M β s * missedTotal ν J Λ β L R ≤ E) →
      ∀ f g : Ramp.Channel.Field → ℝ,
        Continuous f → Continuous g →
        DependsOn f ((J ∪ P : Finset Site) : Set Site) →
        DependsOn g ((J ∪ Q : Finset Site) : Set Site) →
        (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
        residualCovariance ν J f g ≤ 3*d + E := by
  obtain ⟨K,hK,he⟩ := lattice hν hβ
  refine ⟨K,hK,?_⟩
  intro s J P Q L R M d E hs hj hp hq hM hL hR hl hr hx hy hd ha hb hc f g hf hg hf' hg' hF hG
  let U := J ∪ (P ∪ Q) ∪ (L.support ∪ R.support)
  have hJU : J ⊆ U := subset_union_left.trans subset_union_left
  have hPU : P ⊆ U := (subset_union_left.trans subset_union_right).trans subset_union_left
  have hQU : Q ⊆ U := (subset_union_right.trans subset_union_right).trans subset_union_left
  have hLU : L.support ⊆ U := subset_union_left.trans subset_union_right
  have hRU : R.support ⊆ U := subset_union_right.trans subset_union_right
  have hP : P ⊆ U \ (J ∪ Q) := by
    intro x hx
    refine mem_sdiff.mpr ⟨hPU hx,fun h => ?_⟩
    have := hp x hx
    rcases mem_union.mp h with hz|hz
    · have := hj x hz
      omega
    · have := hq x hz
      omega
  have hQ : Q ⊆ U \ (J ∪ L.support) := by
    intro y hy
    refine mem_sdiff.mpr ⟨hQU hy,fun h => ?_⟩
    have := hq y hy
    rcases mem_union.mp h with hz|hz
    · have := hj y hz
      omega
    · have := hl y hz
      omega
  have hdist (x) (h : x ∈ L.support) (y) (k : y ∈ R.support) :
      (s:ℝ)+1+s < dist x y := by
    rw [dist_comm,dist_eq_norm]
    exact lt_of_lt_of_le (by linarith only [show (1:ℝ) ≤ s from Nat.one_le_cast.mpr hs])
      (height_distance (hl x h) (hr y k))
  have hxf (x) (h : x ∈ L.support) (z) (hz : z ∈ J ∪ P) : z ∉ move x (box s) :=
    (mem_union.mp hz).elim (fun k => off_layer hs (hj z k) (.inl (hl x h))) (hx x h z)
  have hyg (y) (h : y ∈ R.support) (z) (hz : z ∈ J ∪ Q) : z ∉ move y (box s) :=
    (mem_union.mp hz).elim (fun k => off_layer hs (hj z k) (.inr (hr y h))) (hy y h z)
  have hs' (V : Finset Site) :
      ∀ᶠ Λ : Finset Site in atTop, ∀ x ∈ V, move x (box (s+1)) ⊆ Λ :=
    (eventually_all_finset V).mpr fun x _ => eventually_ge_atTop _
  have ht := tendsto_bare_unit (X := boxSum ν s) hν hJU hf
    (hf'.mono (coe_subset.mpr (union_subset hJU hPU))) hF hg
    (hg'.mono (coe_subset.mpr (union_subset hJU hQU))) hG
  apply le_of_tendsto ht
  filter_upwards [free_resamples U,eventually_ge_atTop U,hs' L.support,hs' R.support,hc,
    settled hν _ _ _ _ ha,settled hν _ _ _ _ hb] with Λ hΛ hu hm hn hc' ha' hb'
  exact (he s hΛ hu hJU hP hQ hLU hRU hM hL hR hm hn hdist hxf hyg hd ⟨ha',hb'⟩
    f g hf hF hf' hg hG hg').trans (add_le_add le_rfl hc')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end
