module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reading
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Module

/-!
# Exhaustion of a real graph by increasing diamonds

The two real coordinates of a graph pair can be approximated
independently. Directedness puts them in the same diamond. This
gives convergence of every scalar resolvent reading and a Fatou
bound for the integrated positive defect.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Axis

open UniqueCFT.Modular ClosedSubmodule Complex Filter MeasureTheory Set
open scoped InnerProductSpace Topology ENNReal

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K : ClosedSubmodule ℝ H} {L : ClosedSubmodule ℝ E} {x : H} {t : ℝ}

/-- Test graph scores on a dense family of real coordinates. -/
theorem value_le_of_dense {D : Set H} (hd : closure D = (K : Set H)) {r : ℝ}
    (h : ∀ p ∈ D, ∀ q ∈ D, trial x t (p + I • q) (p - I • q) ≤ r) : value K x t ≤ r := by
  refine value_le fun a b hab => ?_
  obtain ⟨z, hz, he⟩ := mem_mulI_iff.mp hab.2
  let p := (1/2 : ℝ) • (a + b)
  let q := (1/2 : ℝ) • z
  have hm : (p, q) ∈ closure (D ×ˢ D) := by
    rw [closure_prod_eq, hd]
    exact ⟨K.smul_mem _ hab.1, K.smul_mem _ hz⟩
  have hc : IsClosed {u : H × H | trial x t (u.1 + I • u.2) (u.1 - I • u.2) ≤ r} :=
    isClosed_le (by unfold trial; fun_prop) continuous_const
  have ha : p + I • q = a := by unfold p q; rw [smul_comm I, ← he]; module
  have hb : p - I • q = b := by unfold p q; rw [smul_comm I, ← he]; module
  have hh : trial x t (p + I • q) (p - I • q) ≤ r :=
    closure_minimal (s := D ×ˢ D) (fun u hu => h u.1 hu.1 u.2 hu.2) hc hm
  rwa [ha, hb] at hh

theorem value_le_of_le {K' : ClosedSubmodule ℝ H} (hk : K ≤ K') (x : H) (ht : 0 < t) :
    value K x t ≤ value K' x t :=
  value_mono (V := LinearIsometry.id) (K := K) (L := K') (fun _ hz => hk hz) x ht

structure Exhausts (A : ℕ → ClosedSubmodule ℝ H) (K : ClosedSubmodule ℝ H) : Prop where
  increasing : Monotone A
  dense : closure (⋃ n, (A n : Set H)) = (K : Set H)

variable {A : ℕ → ClosedSubmodule ℝ H} {B : ℕ → ClosedSubmodule ℝ E}

theorem Exhausts.le (ha : Exhausts A K) (n : ℕ) : A n ≤ K := by
  intro y hy
  exact show y ∈ (K : Set H) from ha.dense ▸
    subset_closure (mem_iUnion.mpr ⟨n, hy⟩ : y ∈ ⋃ n, (A n : Set H))

theorem Exhausts.value_limit (ha : Exhausts A K) (x : H) (ht : 0 < t) :
    Tendsto (fun n => value (A n) x t) atTop (𝓝 (value K x t)) := by
  have hm : Monotone fun n => value (A n) x t := fun _ _ h =>
    value_le_of_le (ha.increasing h) x ht
  have hb : BddAbove (range fun n => value (A n) x t) :=
    ⟨value K x t, Set.forall_mem_range.mpr fun n => value_le_of_le (ha.le n) x ht⟩
  have he : value K x t = ⨆ n, value (A n) x t := by
    refine le_antisymm (value_le_of_dense ha.dense ?_)
      (ciSup_le fun n => value_le_of_le (ha.le n) x ht)
    intro p hp q hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    obtain ⟨j, hj⟩ := mem_iUnion.mp hq
    have hp' : p ∈ A (max i j) := ha.increasing (le_max_left _ _) hi
    have hq' : q ∈ A (max i j) := ha.increasing (le_max_right _ _) hj
    refine le_trans (trial_le x ht ?_) (le_ciSup hb (max i j))
    constructor
    · rw [show p + I • q + (p - I • q) = p + p by abel]
      exact add_mem hp' hp'
    · rw [show p + I • q - (p - I • q) = I • (q + q) by rw [smul_add]; abel]
      exact mulI_mem (add_mem hq' hq')
  rw [he]
  exact tendsto_atTop_ciSup hm hb

theorem Exhausts.maps (ha : Exhausts A K) (hb : Exhausts B L)
    {V : H →ₗᵢ[ℂ] E} (hu : ∀ n, ∀ z ∈ A n, V z ∈ B n) (z : H) (hz : z ∈ K) :
    V z ∈ L := by
  have hz' : z ∈ closure (⋃ n, (A n : Set H)) := ha.dense.symm ▸ hz
  refine closure_minimal ?_ (L.isClosed.preimage V.continuous) hz'
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  exact hb.le i (hu i _ hi)

theorem Exhausts.defect_le (ha : Exhausts A K) (hb : Exhausts B L)
    (V : H →ₗᵢ[ℂ] E) (x : H) :
    defect V K L x ≤ liminf (fun n => defect V (A n) (B n) x) atTop := by
  let F := fun n t => ENNReal.ofReal (value (B n) (V x) t - value (A n) x t)
  have hm (n) : AEMeasurable (F n) (volume.restrict (Ioi (0 : ℝ))) :=
    (((continuousOn_value (B n) (V x)).sub (continuousOn_value (A n) x)).aemeasurable
      measurableSet_Ioi).ennreal_ofReal
  refine le_trans ?_ (lintegral_liminf_le' (u := atTop) hm)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (ENNReal.tendsto_ofReal
    ((hb.value_limit (V x) ht).sub (ha.value_limit x ht))).liminf_eq.ge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Axis
end
