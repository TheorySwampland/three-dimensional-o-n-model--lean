module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Lattice
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Blue
import Mathlib.Tactic.Abel

/-!
# Ordinary leg exchange in the full free state

All charge supports and all external labels are fixed while the box
grows. This gives `large-charge/dipole.md` (3) and
`xy-threshold/separation.md` (5) without any normalization by a
possibly small two-point function.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open scoped Topology

variable {β : ℝ} {p r : Charge Site}

theorem tendsto_readCharge (hβ : 0 ≤ β) (p : Charge Site) :
    Tendsto (fun Λ => readCharge (freeLaw β Λ) p) atTop (𝓝 (readCharge (freeState β) p)) :=
  ((continuous_readCharge p).tendsto _).comp
    (tendsto_freeLaw hβ (Ω := id) (fun S => eventually_ge_atTop S))

theorem freeState_ginibre (hβ : 0 ≤ β) (hp : LocalCharge p) (hr : LocalCharge r) :
    2 * readCharge (freeState β) p * readCharge (freeState β) r ≤
      readCharge (freeState β) (p*r) + readCharge (freeState β) (p/r) := by
  refine le_of_tendsto_of_tendsto (((tendsto_readCharge hβ p).const_mul 2).mul
    (tendsto_readCharge hβ r)) ((tendsto_readCharge hβ (p*r)).add
      (tendsto_readCharge hβ (p/r))) ?_
  filter_upwards [hp.finite hβ, hr.finite hβ, (hp.mul hr).finite hβ,
    (hp.div hr).finite hβ, eventually_ge_atTop ({0} : Finset Site)] with Λ ha hb hc hd h
  have h0 := h (Finset.mem_singleton_self 0)
  have hf := Current.fourier_product_lower (freeGraph hβ Λ).charge (freeGraph hβ Λ).nonneg
    (relabel (retract h0) p) (relabel (retract h0) r)
  rw [Current.fourier_product, ← map_mul, ← map_div, ha h0, hb h0, hc h0, hd h0] at hf
  linarith only [hf]

/-- A single transfer across two integer-charge clusters in the difference
orientation, with the background of both physical sources retained. -/
theorem freeState_crossing (hβ : 0 ≤ β) (hp : LocalCharge p) (hr : LocalCharge r)
    (P N R S : List Site) (h : p/r = clusters P N R S) (hn : N.length < P.length) :
    readCharge (freeState β) p * readCharge (freeState β) r ≤
      legSum P (fun a => legSum R (fun c =>
        readCharge (freeState β) (p * evaluation c / evaluation a) *
          readCharge (freeState β) (r * evaluation a / evaluation c))) := by
  have ht : Tendsto (fun Λ => legSum P (fun a => legSum R (fun c =>
      readCharge (freeLaw β Λ) (p * evaluation c / evaluation a) *
        readCharge (freeLaw β Λ) (r * evaluation a / evaluation c)))) atTop
      (𝓝 (legSum P (fun a => legSum R (fun c =>
        readCharge (freeState β) (p * evaluation c / evaluation a) *
          readCharge (freeState β) (r * evaluation a / evaluation c))))) :=
    tendsto_legSum P fun _ _ => tendsto_legSum R fun _ _ =>
      (tendsto_readCharge hβ _).mul (tendsto_readCharge hβ _)
  refine le_of_tendsto_of_tendsto ((tendsto_readCharge hβ p).mul (tendsto_readCharge hβ r)) ht ?_
  have he : ∀ᶠ Λ : Finset Site in atTop, ∀ a ∈ P, ∀ c ∈ R, ∀ h0 : (0 : Site) ∈ Λ,
      fourier (freeGraph hβ Λ).charge (freeGraph hβ Λ).coupling
        (relabel (retract h0) (p * evaluation c / evaluation a)) =
          readCharge (freeLaw β Λ) (p * evaluation c / evaluation a) ∧
      fourier (freeGraph hβ Λ).charge (freeGraph hβ Λ).coupling
        (relabel (retract h0) (r * evaluation a / evaluation c)) =
          readCharge (freeLaw β Λ) (r * evaluation a / evaluation c) := by
    refine eventually_list P fun a _ => eventually_list R fun c _ => ?_
    filter_upwards [((hp.mul (local_evaluation c)).div (local_evaluation a)).finite hβ,
      ((hr.mul (local_evaluation a)).div (local_evaluation c)).finite hβ] with Λ ha hc h0
    exact ⟨ha h0, hc h0⟩
  filter_upwards [hp.finite hβ, hr.finite hβ, he, eventually_ge_atTop ({0} : Finset Site)]
    with Λ ha hb hc hΛ
  have h0 := hΛ (Finset.mem_singleton_self 0)
  let f := retract h0
  have hf := fourier_crossing (freeGraph hβ Λ) (freeGraph hβ Λ).nonneg
    (relabel f p) (relabel f r) (P.map f) (N.map f) (R.map f) (S.map f)
    (by rw [← map_div, h, relabel_clusters]) (by simpa only [List.length_map] using hn)
  rw [← ha h0, ← hb h0]
  refine hf.trans_eq ?_
  simp only [legSum_map]
  refine legSum_congr fun a hpa => legSum_congr fun c hrc => ?_
  have h' := hc a hpa c hrc h0
  simp only [map_div, map_mul, relabel_evaluation] at h'
  exact congrArg₂ (· * ·) h'.1 h'.2

/-- The chosen positive label at `a` may be paired with any negative
label in `T`, including one at the same site. -/
theorem freeState_leg (hβ : 0 ≤ β) (hp : LocalCharge p) (hr : LocalCharge r)
    (a : Site) (L T : List Site) (h : p / r = evaluation a * labels L / labels T) :
    readCharge (freeState β) p * readCharge (freeState β) r ≤
      legSum T (fun c => readCharge (freeState β) (p * evaluation c / evaluation a) *
        readCharge (freeState β) (r * evaluation a / evaluation c)) := by
  have he : p/r = clusters [a] [] T L := by
    rw [h, clusters, labels_cons, labels_nil, mul_one, div_one]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  simpa only [legSum_cons, legSum_nil, add_zero] using
    freeState_crossing hβ hp hr [a] [] T L he (by simp)

/-- The separated-cluster estimate in terms of the full dot-product
kernel. Only the positively charged cluster needs a strict excess. -/
theorem freeState_separation (hβ : 0 ≤ β) (P N R S : List Site)
    (hn : N.length < P.length) :
    readCharge (freeState β) (clusters P N R S) ≤
      legSum P (fun a => legSum R (fun c => spinTwoPoint (freeState β) (c-a))) := by
  have h := freeState_crossing hβ (local_clusters P N R S) local_one P N R S (div_one _) hn
  rw [readCharge_one, mul_one] at h
  refine h.trans (legSum_mono fun a _ => legSum_mono fun c _ => ?_)
  rw [one_mul, ← freeState_dipole hβ]
  exact mul_le_of_le_one_left (((local_evaluation a).div (local_evaluation c)).nonneg hβ)
    ((le_abs_self _).trans (abs_readCharge_le _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
end
