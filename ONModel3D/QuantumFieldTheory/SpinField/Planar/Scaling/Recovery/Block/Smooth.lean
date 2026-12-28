module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Smooth.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Smooth.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Smooth.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A finite list of magnetic tests on a compact subset

Only the auxiliary board grows with the size of the compact set.
An open neighborhood supplies room for the bumps. The physical
site weights and the magnetic unit are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Smooth

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Recovery.Smooth (cost cost_pos row_modulus mean_bound board)
open scoped Topology

variable {D : Set (Point 2)} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {A p L : ℝ}

theorem net_of_bound (hD : IsOpen D) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : 1 ≤ p) (hL : 0 < L) (hg : ∀ n, Charge.Regular (boxSum ν) p L n)
    (hA : 0 < A) (hu : ∀ᶠ a : Spacing in atBot,
      a.val ^ 3 * (z a).val ≤ A * Critical.amplitude ν (meshRadius a)) :
    Net D ν S z := by
  classical
  intro U hU hs C d hC hd
  rcases U.eq_empty_or_nonempty with h|hn
  · refine ⟨{0},?_,?_⟩
    · intro f hf
      rw [Finset.mem_singleton.mp hf]
      exact ⟨HasCompactSupport.zero,by simp⟩
    filter_upwards with a V hV w _ k
    have h₀ : V = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
      have := hV hx
      simp [h] at this
    refine ⟨0,Finset.mem_singleton_self _,?_⟩
    simpa [h₀] using hd.le
  obtain ⟨M,hM⟩ := hU.isBounded.exists_norm_le
  obtain ⟨K,hK⟩ := exists_nat_gt M
  have hk : ∀ x ∈ U, ‖x‖ ≤ (K:ℝ) := fun x hx => (hM x hx).trans hK.le
  let A' := A * factor K
  have hc := cost_pos (show 0 < A' from mul_pos hA (factor_pos K)) hC
  let ε := min 1 (d^2 / cost A' C)
  have hε : 0 < ε := lt_min zero_lt_one (by positivity)
  have hd' : cost A' C * ε ≤ d^2 := (le_div_iff₀' hc).mp (min_le_right _ _)
  obtain ⟨δ,hδ,hr⟩ := row_modulus hν hp hL hg hε
  obtain ⟨ρ,hρ,hcover⟩ := hU.exists_cthickening_subset_open hD hs
  let r := min (min 1 ρ) (δ/4)
  have hr₀ : 0 < r := by unfold r; positivity
  have hr₁ : 4*r ≤ δ := (le_div_iff₀' (by norm_num : (0:ℝ) < 4)).mp (min_le_right _ _)
  obtain ⟨h₁,h₂⟩ : r ≤ 1 ∧ r ≤ ρ := le_min_iff.mp (min_le_left _ _)
  obtain ⟨ι,hι,⟨T⟩⟩ := exists_cover hU hn hk hr₀ h₁ ((Metric.cthickening_mono h₂ _).trans hcover)
  obtain ⟨B,hB⟩ := T.round (by positivity : 0 < 1000000*C) hε
  let I := (B ×ˢ (Finset.univ : Finset (Fin (2 : ℕ+).val))).image
    (fun u => T.window u.1 u.2)
  refine ⟨I,?_,?_⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hf
    exact T.window_inside _ _
  filter_upwards [hu, (tendsto_fine K).eventually hr, tendsto_spacing_zero.eventually_le_const
    (by positivity : 0 < r/4)] with a hua hra ha V hV w hw k
  let t := a.val ^ 3 * (z a).val
  have ht : 0 < t := mul_pos (pow_pos a.property _) (z _).property
  let v (x : Site) := w x / t
  have hv (x) (hx : x ∈ V) : |v x| ≤ C := by
    rw [show v x = w x / t from rfl,abs_div,abs_of_pos ht,div_le_iff₀ ht]
    exact (hw x hx).trans_eq (mul_assoc ..)
  obtain ⟨b,hb,hb'⟩ := hB _ (T.coefficient_bound ha hC hV hv)
  have hua' : t ≤ A' * Critical.amplitude ν (meshRadius (fine K a)) := by
    unfold A'
    rw [mul_assoc]
    exact hua.trans (mul_le_mul_of_nonneg_left (amplitude hν K a) hA.le)
  have he := T.energy hν hC hε (min_le_left ..) ha ht.le hua'
    (fun x y hxy => hra x y ((closer K a x y).trans (hxy.trans hr₁))) hV hv (hb' a)
  refine ⟨T.window b k,Finset.mem_image.mpr
    ⟨(b,k),Finset.mem_product.mpr ⟨hb,Finset.mem_univ _⟩,rfl⟩,?_⟩
  have herr (σ : SpinConfiguration 2) :
      (∑ x ∈ V, w x * (σ x).val k) - ((z a).val • S a σ) (T.window b k) =
      weightedSpin (board (fine K a)) (fun x => t * T.difference a V v b x) σ k := by
    have h₀ (x) : a.val ^ 3 * (z a).val * v x = w x := mul_div_cancel₀ _ ht.ne'
    simpa only [h₀] using! T.error_eq hS z hV v b k σ
  refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun σ =>
    congrArg abs (herr σ)))) (mean_bound hν hd (he.trans hd') k)

theorem net (hD : IsOpen D) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tendsto (law ν S z) atBot (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hp : 1 ≤ p) (hL : 0 < L) (hg : ∀ n, Charge.Regular (boxSum ν) p L n) :
    Net D ν S z := by
  obtain ⟨A,_,hA,_,hu⟩ := Recovery.Smooth.unit_bounds hν hS h hμ
  exact net_of_bound hD hν hS hp hL hg hA (hu.mono fun _ ha => ha.1)

theorem net_of_limit (hD : IsOpen D) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tendsto (law ν S z) atBot (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) :
    Net D ν S z := by
  obtain ⟨η,L,hη,hL,hg⟩ := Recovery.Smooth.regular hν hS ⟨z,μ,h,hμ⟩
  exact net hD hν hS h hμ (by linarith only [hη]) hL hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Smooth
end
