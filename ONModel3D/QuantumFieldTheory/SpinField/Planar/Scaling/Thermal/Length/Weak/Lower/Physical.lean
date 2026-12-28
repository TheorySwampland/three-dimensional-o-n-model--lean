module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Lower.Graph

/-! Apply the clock budget to the physical row of an axial field
path. Intact translated cubes can lie inside arbitrary contracted graphs.
The ghost radius may be chosen arbitrarily small and positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical Arrival NonGaussian NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)

namespace Lower

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {q r : Option I → ℝ} {β f t : ℝ} {s B N : ℕ} {z : Site} {D : Finset Site}

/-- Sites with depleted ordinary row below the required share of the
infinite-volume susceptibility. -/
def bad (G : Bridge.Graph I E) (r : I → ℝ) (P : Site → I) (D : Finset Site) (s : ℕ) (v : ℝ) :=
  D.filter (fun i => (∑ j ∈ box (3*s), response G r (P i) (P j)) < v)

theorem physical (G : Bridge.Graph I E) (P : Site → I) (S : Finset I) (ht : 0 ≤ t)
    (hβ : β ∈ Set.Ioc 0 betaChi) (hB : 6 ≤ B)
    (hc : 54 * slidingConstant * expense ≤ B) (hs : B ≤ s)
    (hx : ∀ i ∈ D, ‖i‖ + (↑(s/B : ℕ) : ℝ) ≤ 3*(s:ℝ))
    (hq : 0 ≤ q) (hb : 0 < q none) (hr : 0 ≤ r) (hR : r ≤ q) (he : r none = q none)
    (hf : 0 ≤ f) (hf' : f ≤ level β s * Real.sqrt (q none))
    (hcap : ∀ i ∈ box (3*s), response (ghost G S ht) q (some (P i)) none ≤ f)
    (hl : ∀ i ∈ D, ∀ v ∈ box (s/B), spinTwoPoint (XY.freeState β) v ≤
      response G (q ∘ some) (P i) (P (i+v)) + 12 * axial (XY.freeState β) s) :
    ((bad G (r ∘ some) P D s (portion B * X β s)).card:ℝ) * (portion B * X β s) ≤
      Loss.damage (ghost G S ht) q (box (3*s)) (some ∘ P) r := by
  have h₀ : ∀ i : Option I, i ≠ none → erase i = 1 := by
    rintro (_|i) h
    · exact (h rfl).elim
    rfl
  have h₁ : f^2 / q none ≤ level β s ^ 2 := by
    rw [div_le_iff₀ hb]
    exact (pow_le_pow_left₀ hf hf' 2).trans_eq (by rw [mul_pow,Real.sq_sqrt hb.le])
  have h := count (ghost G S ht) (some ∘ P) hβ hB hc hs hx hq
    erase_nonneg erase_le h₀ hb hr hR he h₁ hcap
    (fun i hi v hv => by rw [Function.comp_apply,Function.comp_apply,response_erase]
                         exact hl i hi v hv)
  simpa only [bad,Function.comp_apply,response_erase] using h

theorem lattice (π : ↥(box N) → I) (S : Finset I) (ht : 0 ≤ t)
    (hβ : β ∈ Set.Ioc 0 betaChi) (hB : 6 ≤ B)
    (hc : 54 * slidingConstant * expense ≤ B) (hs : B ≤ s)
    (hx : ∀ i ∈ D, ‖i‖ + (↑(s/B : ℕ) : ℝ) ≤ 3*(s:ℝ))
    (hq : 0 ≤ q) (hb : 0 < q none) (hr : 0 ≤ r) (hR : r ≤ q) (he : r none = q none)
    (hf : 0 ≤ f) (hf' : f ≤ level β s * Real.sqrt (q none))
    (hclear : Linear.Clear ((q ∘ some) ∘ π) z (4*s)) :
    let G := Ring.identify (freeGraph hβ.1.le (box N)) π
    let P := π ∘ place N z
    (∀ i ∈ box (3*s), response (ghost G S ht) q (some (P i)) none ≤ f) →
      ((bad G (r ∘ some) P D s (portion B * X β s)).card:ℝ) * (portion B * X β s) ≤
        Loss.damage (ghost G S ht) q (box (3*s)) (some ∘ P) r := by
  intro G P hcap
  exact physical G P S ht hβ hB hc hs hx hq hb hr hR he hf hf' hcap
    fun i hi => near hβ hB π _ hclear i (hx i hi)

end Lower
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
