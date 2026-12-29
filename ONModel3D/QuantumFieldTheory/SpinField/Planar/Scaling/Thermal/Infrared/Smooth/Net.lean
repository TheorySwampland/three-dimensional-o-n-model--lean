module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Smooth.Round

/-! A single finite magnetic net covers a compact region on all late rows.
The susceptibility hypothesis is local in physical radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Planar.Recovery (location)
open Planar.Recovery.Smooth (cost cost_pos board)
open Planar.Recovery.Block.Smooth
open scoped Topology

variable {D : Set (Point 2)} {ν : ℕ → ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {z a : ℕ → Spacing} {A p L : ℝ}

theorem net_of_bound (hD : IsOpen D) (hν : ∀ i, Mesh.Input (ν i)) (hS : IsRawField S)
    (ha : Tendsto a atTop atBot) (hp : 1 ≤ p) (hL : 0 < L)
    (hg : ∀ B > (0:ℝ), ∀ᶠ i : ℕ in atTop, ∀ n : ℕ, (n:ℝ) ≤ B * (a i).val⁻¹ →
      Charge.Regular (boxSum (ν i)) p L n)
    (hA : 0 < A) (hu : ∀ᶠ i in atTop,
      (a i).val ^ 3 * (z i).val ≤ A * Critical.amplitude (ν i) (meshRadius (a i))) :
    Moving.Net D ν S z a := by
  classical
  intro U hU hs C d hC hd
  rcases U.eq_empty_or_nonempty with h|hn
  · refine ⟨{0},?_,?_⟩
    · intro f hf
      rw [Finset.mem_singleton.mp hf]
      exact ⟨HasCompactSupport.zero,by simp⟩
    filter_upwards with i V hV w _ k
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
  obtain ⟨δ,hδ,hr⟩ := row_modulus hp hL hε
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
  have he : ∀ᶠ i in atTop,
      Charge.Regular (boxSum (ν i)) p L (meshRadius (fine K (a i))) := by
    filter_upwards [hg (scale K) (Nat.cast_pos.mpr (scale_pos K)),
      (tendsto_spacing_zero.comp ha).eventually_le_const one_pos] with i hi hi'
    apply hi
    rw [fine_radius,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left
      (by
        simpa only [one_div] using
          (le_div_iff₀ (a i).property).mpr (meshRadius_mul_le_one hi')) (Nat.cast_nonneg _)
  filter_upwards [hu,he, ((tendsto_fine K).comp ha).eventually hr,
    (tendsto_spacing_zero.comp ha).eventually_le_const
      (by positivity : 0 < r/4)] with i hua hgi hra hai V hV w hw k
  let t := (a i).val ^ 3 * (z i).val
  have ht : 0 < t := mul_pos (pow_pos (a i).property _) (z _).property
  let v (x : Site) := w x / t
  have hv (x) (hx : x ∈ V) : |v x| ≤ C := by
    rw [show v x = w x / t from rfl,abs_div,abs_of_pos ht,div_le_iff₀ ht]
    exact (hw x hx).trans_eq (mul_assoc ..)
  obtain ⟨b,hb,hb'⟩ := hB _ (T.coefficient_bound hai hC hV hv)
  have hua' : t ≤ A' * Critical.amplitude (ν i) (meshRadius (fine K (a i))) := by
    unfold A'
    rw [mul_assoc]
    exact hua.trans (mul_le_mul_of_nonneg_left (amplitude (hν i) K (a i)) hA.le)
  have he := energy T (hν i) hC hε (min_le_left ..) hai ht.le hua'
    (fun x y hxy => hra (hν i) hgi x y ((closer K (a i) x y).trans (hxy.trans hr₁))) hV hv (hb' (a i))
  refine ⟨T.window b k,Finset.mem_image.mpr
    ⟨(b,k),Finset.mem_product.mpr ⟨hb,Finset.mem_univ _⟩,rfl⟩,?_⟩
  have herr (σ : SpinConfiguration 2) :
      (∑ x ∈ V, w x * (σ x).val k) - ((z i).val • S (a i) σ) (T.window b k) =
      weightedSpin (board (fine K (a i))) (fun x => t * T.difference (a i) V v b x) σ k := by
    have h₀ (x) : (a i).val ^ 3 * (z i).val * v x = w x := mul_div_cancel₀ _ ht.ne'
    simpa only [h₀] using! T.error_eq hS (fun _ => z i) hV v b k σ
  refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun σ =>
    congrArg abs (herr σ)))) (mean_bound (hν i) hd (he.trans hd') k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth
end
