module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Restriction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Compress
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Reduce
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Removing the high digits can be done before embedding into
a larger layer. The same reduced matrix then controls all layers
that contain the original support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Digit

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Plane (Bit block block_mono mem_block)
open Equator.Plane.Bridge (Row Config)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (atom sampleAtom restrict Whole)
open Equator.Loop.Time.Light.Edge
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {B : Finset UniqueCFT.Entropy.Sweep.Site} {s t : Finset Bit} {i d k : ℕ}

open Matrix

private theorem uniform_average {i : Bit} (hi : i ∈ s) (M : Matrix (Row s) (Row s) ℂ) :
    ∃ N : Matrix (Row (s.erase i)) (Row (s.erase i)) ℂ, ‖N‖ ≤ ‖M‖ ∧
      ∀ ⦃u⦄ (hs : s ⊆ u), average (hs hi) * Wave.onRegion hs M * average (hs hi) =
        Wave.onRegion ((Finset.erase_subset i s).trans hs) N * average (hs hi) := by
  obtain ⟨N,hN,he⟩ := average_local hi M
  refine ⟨N,hN,?_⟩
  intro u hs
  let T := Matrix.toEuclideanCLM (n := Row s) (𝕜 := ℂ)
  let F := (regionHom hs).comp T.symm.toStarAlgHom
  have hF (P : Matrix (Row s) (Row s) ℂ) : F (T P) = Wave.onRegion hs P := by
    change regionHom hs (T.symm (T P)) = Wave.onRegion hs P
    rw [StarAlgEquiv.symm_apply_apply, regionHom_apply]
  have hA : F (average hi) = average (hs hi) := by
    rw [Edge.average, map_smul, map_add, map_one, ← swap_eq_matrix hi]
    change (1/2 : ℂ) • (1 + F (T (flipMatrix hi))) = average (hs hi)
    rw [hF, ← swap_eq_onRegion]
    rfl
  have hR : F (Wave.onRegion (Finset.erase_subset i s) N) =
      Wave.onRegion ((Finset.erase_subset i s).trans hs) N := by
    change regionHom hs (T.symm (Wave.onRegion (Finset.erase_subset i s) N)) = _
    rw [regionHom_apply, onRegion_trans]
  have he' := congrArg F he
  change F (average hi * T M * average hi) =
    F (Wave.onRegion (Finset.erase_subset i s) N * average hi) at he'
  simpa only [map_mul, hA, hF, hR] using he'

private theorem uniform_reduce (hst : s ⊆ t) (M : Matrix (Row t) (Row t) ℂ) :
    ∃ N : Matrix (Row s) (Row s) ℂ, ‖N‖ ≤ ‖M‖ ∧
      ∀ ⦃u⦄ (htu : t ⊆ u) (x y : EuclideanSpace ℂ (Row u)) {a b : ℝ},
        0 ≤ a → 0 ≤ b → ‖x‖ ≤ a → ‖y‖ ≤ b →
        (∀ i (hi : i ∈ t \ s), ‖average (htu (Finset.mem_sdiff.mp hi).1) x - x‖ ≤ toll i * a) →
        (∀ i (hi : i ∈ t \ s), ‖average (htu (Finset.mem_sdiff.mp hi).1) y - y‖ ≤ toll i * b) →
        ‖⟪x,Wave.onRegion htu M y⟫_ℂ - ⟪x,Wave.onRegion (hst.trans htu) N y⟫_ℂ‖ ≤
          4 * ‖M‖ * a * b * ∑ i ∈ t \ s, toll i := by
  revert hst M
  refine Finset.strongInductionOn t ?_
  intro t ih hst M
  by_cases h : t ⊆ s
  · obtain rfl := Finset.Subset.antisymm h hst
    refine ⟨M,le_rfl,?_⟩
    intros
    simp
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp h
  have hjs : j ∈ t \ s := Finset.mem_sdiff.mpr ⟨hj,hj'⟩
  have hs : s ⊆ t.erase j := fun x hx => Finset.mem_erase.mpr ⟨fun he => hj' (he ▸ hx),hst hx⟩
  obtain ⟨A,ha,havg⟩ := uniform_average hj M
  obtain ⟨N,hn,hN⟩ := ih _ (Finset.erase_ssubset hj) hs A
  refine ⟨N,hn.trans ha,?_⟩
  intro u hu x y b c hb hc hx hy hdx hdy
  have he := (Finset.erase_subset j t).trans hu
  have hsub : t.erase j \ s ⊆ t \ s := Finset.sdiff_subset_sdiff_left s (Finset.erase_subset _ _)
  have hr := hN he x y hb hc hx hy (fun i hi => hdx i (hsub hi)) (fun i hi => hdy i (hsub hi))
  have hl := one_error hu hj M A ha (havg hu) x y hx hy (hdx j hjs) (hdy j hjs)
  have hp : 0 ≤ ∑ i ∈ t.erase j \ s, toll i := Finset.sum_nonneg fun _ _ => toll_nonneg _
  have ht : (∑ i ∈ t \ s, toll i) = toll j + ∑ i ∈ t.erase j \ s, toll i := by
    rw [Finset.erase_sdiff_comm, Finset.add_sum_erase _ _ hjs]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪x,Wave.onRegion he A y⟫_ℂ _).trans ?_
  refine (add_le_add hl hr).trans ?_
  rw [ht,mul_add]
  gcongr

theorem uniform_block (hd : d ≤ k) (M : Matrix (Row (block k B)) (Row (block k B)) ℂ)
    (hM : ‖M‖ ≤ 1) :
    ∃ N : Matrix (Row (block d B)) (Row (block d B)) ℂ, ‖N‖ ≤ 1 ∧
      ∀ p : Index, block k B ⊆ Patch.total p →
        Reduced B d p 1 (Coarse.act (block k B) M p) (Coarse.act (block d B) N p) := by
  have ht : block d B ⊆ block k B := block_mono hd (Finset.Subset.refl _)
  obtain ⟨N,hN,h⟩ := uniform_reduce ht M
  refine ⟨N,hN.trans hM,fun p hs => ?_⟩
  rw [Coarse.act_of_subset M hs,Coarse.act_of_subset N (ht.trans hs)]
  intro x y a b hx hy
  have ha := (norm_nonneg _).trans hx.1
  have hb := (norm_nonneg _).trans hy.1
  have lo {j : Bit} (hj : j ∈ block k B \ block d B) : j.1 ∈ B ∧ d ≤ j.2 := by
    obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
    have hv := (mem_block.mp hj).1
    exact ⟨hv,le_of_not_gt fun hlt => hn (mem_block.mpr ⟨hv,hlt⟩)⟩
  refine (h hs x y ha hb hx.1 hy.1 (fun j hj => hx.2 j _ (lo hj).1 (lo hj).2)
    (fun j hj => hy.2 j _ (lo hj).1 (lo hj).2)).trans ?_
  have hz : 0 ≤ ∑ j ∈ block k B \ block d B, toll j := Finset.sum_nonneg fun _ _ => toll_nonneg _
  have hsum := toll_sum B k d
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Digit
end
