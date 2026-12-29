module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Weight.Layer
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Transport each digit independently without changing the next time slice -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics hiding move
open UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config hit)
open NonGaussian (betaChi)
open Light.Plane

variable {ν : ProbabilityMeasure Config}

open Equator.Plane (place word digit)
open Equator.Plane.Bridge (hit_iff measurable_hit place_zero place_inj)
open Equator.Plane.Weight (move factor Comparison)
open CenterPlane
open Stiffness.Markov (level)

def cost (i : Bit) : ℝ := Real.exp (factor betaChi * Equator.Plane.Angle.step i.2)

theorem cost_ge (i : Bit) : 1 ≤ cost i := by
  exact Real.one_le_exp (mul_nonneg (by unfold factor; positivity)
    (Equator.Plane.Angle.step_pos _).le)

variable {s u : Finset Bit} {i : Bit}

private theorem flip_angle (k : ℕ) (a : Bool) :
    ∃ t : ℝ, |t| = Equator.Plane.Angle.step k ∧
      ∀ w, digit k w = a → digit k (Equator.Plane.Angle.turn t w) = (!a) ∧
        ∀ j ≠ k, digit j (Equator.Plane.Angle.turn t w) = digit j w := by
  cases a
  · exact ⟨_,abs_of_pos (Equator.Plane.Angle.step_pos _),fun _ => Equator.Plane.Angle.raise⟩
  · exact ⟨-Equator.Plane.Angle.step k,(abs_neg _).trans
      (abs_of_pos (Equator.Plane.Angle.step_pos _)),fun _ => Equator.Plane.Angle.lower⟩

theorem flip_hit (hi : i ∈ s) (q : Row s) :
    ∃ t : ℝ, |t| = Equator.Plane.Angle.step i.2 ∧
      Set.MapsTo (move (place i.1) t) (hit q) (hit (flip hi q)) := by
  obtain ⟨t,ht,h⟩ := flip_angle i.2 (q ⟨i,hi⟩)
  refine ⟨t,ht,?_⟩
  intro σ hσ
  have he := hit_iff.mp hσ
  obtain ⟨h₁,h₂⟩ := h (σ (place i.1)) (he ⟨i,hi⟩)
  apply hit_iff.mpr
  intro j
  rw [flip_apply]
  split
  · rename_i hj
    subst j
    change digit i.2 (move (place i.1) t σ (place i.1)) = _
    rw [move,Function.update_self,h₁]
  · rename_i hj
    refine Eq.trans ?_ (he j)
    rw [word,word]
    by_cases h₀ : j.val.1 = i.1
    · rw [h₀,move,Function.update_self]
      exact h₂ _ (fun heq => hj (Subtype.ext (Prod.ext h₀ heq)))
    rw [move,Function.update_of_ne (place_inj.ne h₀)]

theorem trim_flip (hs : s ⊆ u) (hi : i ∈ u) (q : Row u) (hj : i ∈ s) :
    Wave.restrictBits hs (flip hi q) = flip hj (Wave.restrictBits hs q) := by
  funext j
  by_cases h : j.val = i
  · simp [Wave.restrictBits,flip_apply,Subtype.ext_iff,h]
  · simp [Wave.restrictBits,flip_apply,Subtype.ext_iff,h]

theorem trim_fixed (hs : s ⊆ u) (hi : i ∈ u) (q : Row u) (hj : i ∉ s) :
    Wave.restrictBits hs (flip hi q) = Wave.restrictBits hs q := by
  funext j
  have h : j.val ≠ i := fun h => hj (h ▸ j.property)
  simp [Wave.restrictBits,flip_apply,Subtype.ext_iff,h]

theorem layer_compare (hc : Comparison ν (place i.1) betaChi) (hi : i ∈ s)
    (q : Row s) (D : Set Config) (hD : MeasurableSet[observed 2 (level 0 2)] D) :
    (ν.toMeasure.restrict (hit q)).real D ≤
      cost i * (ν.toMeasure.restrict (hit (flip hi q))).real D := by
  obtain ⟨t,ht,hm⟩ := flip_hit hi q
  have hd : MeasurableSet D := hD.1
  rw [measureReal_restrict_apply hd,measureReal_restrict_apply hd,cost,← ht]
  apply hc t _ _ (hd.inter (measurable_hit _)) (hd.inter (measurable_hit _))
  intro σ hσ
  refine ⟨(hD.2 _ _ ?_).mpr hσ.1,hm hσ.2⟩
  intro j hj
  have hne : j ≠ place i.1 := by
    intro he
    change j 0 = 2 at hj
    rw [he,place_zero] at hj
    norm_num at hj
  rw [move,Function.update_of_ne hne]

theorem weight_compare (hc : Comparison ν (place i.1) betaChi) (hi : i ∈ s)
    (q : Row s) :
    UniqueCFT.Entropy.weight (data ν) q ≤
      cost i * UniqueCFT.Entropy.weight (data ν) (flip hi q) := by
  have h := layer_compare hc hi q Set.univ MeasurableSet.univ
  rw [measureReal_restrict_apply_univ,measureReal_restrict_apply_univ] at h
  rwa [UniqueCFT.Entropy.weight,UniqueCFT.Entropy.weight,
    Equator.Plane.Bridge.row_weight,Equator.Plane.Bridge.row_weight]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
