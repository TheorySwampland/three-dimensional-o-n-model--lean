module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Window
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The same initial spacing works for every member of a countable
family of circular regions. The first usable level may depend on
the region, as may the list of original circles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dyadic

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {R t s : ℝ} {n k : ℕ}

open Refined.Section (Axis Allowed)
variable {c d : ℂ} {i j : ℂ × ℝ} {K : Finset (ℂ × ℝ)}

open Refined.Transverse (Circles)

theorem spaced (hK : ∀ i ∈ K, 0 < i.2) :
    ∀ᵐ t : ℝ, t ∈ Ioo (1:ℝ) 2 → ∀ᶠ n in atTop, Spaced K (step t n) := by
  have hh := ae_all_iff.mpr fun i : K => clear (hK i.val i.property)
  filter_upwards [hh] with t ht h
  have hu := (tends (zero_lt_one.trans h.1)).mono_right nhdsWithin_le_nhds
  have hp : Tendsto (fun n => (step t n)^4) atTop (𝓝 0) := by
    simpa using hu.pow 4
  have h₁ := eventually_all.mpr fun i : K => hp.eventually (ge_mem_nhds (hK i.val i.property))
  have h₂ : ∀ᶠ n in atTop, ∀ i j : K, i.val ≠ j.val → (step t n)^4 ≤ dist i.val j.val := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hi : i.val = j.val
    · exact .of_forall fun _ hn => (hn hi).elim
    exact (hp.eventually (ge_mem_nhds (dist_pos.mpr hi))).mono fun _ hn _ => hn
  have h₃ := eventually_all.mpr fun i : K => ht i h
  filter_upwards [h₁,h₂,h₃] with n hn hm hk
  exact ⟨fun i hi => hn ⟨i,hi⟩,fun i hi j hj => hm ⟨i,hi⟩ ⟨j,hj⟩,
    fun i hi => hk ⟨i,hi⟩⟩

def Original (V E : Set ℂ) (K : Finset (ℂ × ℝ)) : Prop :=
  (∀ i ∈ K, 0 < i.2) ∧ frontier V ∪ frontier E ⊆ ⋃ i ∈ K, Metric.sphere i.1 i.2

theorem initial {V : Set ℂ} {X : Set (Set ℂ)} (hV : Circles (frontier V))
    (hX : X.Countable) (he : ∀ E ∈ X, Circles (frontier E)) :
    ∃ t ∈ Ioo (1:ℝ) 2, ∀ E ∈ X, ∃ K, Original V E K ∧
      ∀ᶠ n in atTop, Spaced K (step t (n+1)) := by
  have h₁ (E : X) : ∃ K, Original V E.val K := hV.union (he E.val E.property)
  choose L hl using h₁
  let := hX.to_subtype
  have h₂ := ae_all_iff.mpr fun E : X => spaced (hl E).1
  by_contra hn
  have hm : volume (Ioo (1:ℝ) 2) = 0 := by
    apply measure_mono_null _ (ae_iff.mp h₂)
    intro t ht hf
    refine hn ⟨t,ht,?_⟩
    intro E hE
    exact ⟨L ⟨E,hE⟩,hl ⟨E,hE⟩,(tendsto_add_atTop_nat 1).eventually (hf ⟨E,hE⟩ ht)⟩
  rw [Real.volume_Ioo] at hm
  norm_num at hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dyadic
