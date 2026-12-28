module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.Flow

/-! Charge the selected continuation times at the first failure
of either test. The depth cutoff belongs to the prefix proof
only and disappears in the final bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay

open MeasureTheory NonGaussian
open Twist.Row.Jump (normal)
open Twist.Row.Label (clock)
open Scaling.Thermal.Length.Weak
open Scaling.Thermal.Length.Weak.Choose (admitted)
open Scaling.Thermal.Length.Weak.Stop (flow)
open Prefix (Plan Point)
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [DecidableEq I] {D : (I → ℝ) → ℝ}

def plan (q : I → ℝ) (b : I) (hd : Measurable D) (hm : Antitone D) : Plan I where
  test r := D (Function.update r b (q b))
  measurable := hd.comp (continuous_reset q b).measurable
  decreasing := by
    intro r p h
    apply hm
    intro i
    by_cases hi : i = b
    · simp [hi]
    simp only [Function.update_of_ne hi]
    exact h i
  limit := 0
  depth := 0

variable [Fintype E] (G : Bridge.Graph I E) {s t : ℕ} {A Z : Finset Site}
    (P : Site → I) {q r : I → ℝ}

theorem final_stay (ht : 1 ≤ t) (hs : 7*t ≤ s) (hz : Z ⊆ box (2*s))
    (ha : A ⊆ Weak.region s t) (hr : 0 ≤ r) (he : r ≤ q) (hq : q ≤ 1)
    (hi : Set.InjOn P (Weak.region s t : Set Site))
    (hc : clock q (Weak.region s t \ A) P r ≤ Volume.unit t)
    (y : I) (v : ℝ) (hv : v ∈ Set.Ioo 0 (r y)) :
    let u := Function.update r y v
    Stop.value Z (Choose.weight s) (time q P t) u ≤ allowance q P s t A u ∧
      ∀ j, flow G (box (3*s)) P (Stop.value Z (Choose.weight s) (time q P t)) j u ≤
        flow G (box (3*s)) P (allowance q P s t A) j u + later G P s t Z j u := by
  intro u
  have hi' : Set.InjOn P (↑(Weak.region s t \ A) : Set Site) :=
    hi.mono (show ↑(Weak.region s t \ A) ⊆ (Weak.region s t : Set Site) from
      Finset.coe_subset.mpr Finset.sdiff_subset)
  have h : clock q (Weak.region s t \ A) P u ≤ Volume.unit t + 1 :=
    (clock_add P _ q r u).le.trans (add_le_add hc (clock_step P hi' (he.trans hq) y hv.1.le))
  have hu : 0 ≤ u := Bridge.Sector.update_nonneg hr y hv.1.le
  have hu' : u ≤ q := (Bridge.Sector.update_le r y hv.2.le).trans he
  exact ⟨before P (by omega) hz ha hu' h, step G P (by omega) hs hz ha hu hu' h⟩

theorem draw (W : Bridge.Graph (Option I) E) (p : I → Site) (a : I)
    {Q : Option I → ℝ} (hq : 0 ≤ Q) (hq' : Q ≤ 1) {n L : ℕ}
    (ht : 1 ≤ t) (hs : 7*t ≤ s) (ha : A ⊆ Weak.region s t)
    (hi : Set.InjOn P (Weak.region s t : Set Site))
    {d : (Option I → ℝ) → ℝ} (hd : Measurable d) (hm : Antitone d) (ε : ℝ)
    {K : ℝ≥0∞}
    (hk : ∀ B : Plan (Option I), (∫⁻ x : Point (Option I),
      later W (some ∘ P) s t (admitted p s t n L x.word) x.vertex x.table
        ∂Prefix.law W (some a) (erase*Q) B) ≤ K) :
    let D := gate d ε Q (some ∘ P) s t A
    Choose.draw (box (2*s)) (Choose.weight s) (fun z => target p z (L*t))
      (Choose.limit s t n) W (erase*Q) (some a) none (debit W Q none D (some ∘ P) s t) ≤
      flow W (box (3*s)) (some ∘ P) (allowance (erase*Q) (some ∘ P) s t A) (some a) (erase*Q)
        + K := by
  intro D
  have hD : Measurable D := gate_measurable _ _ _ _ _ _ hd
  have hD' : Antitone D := gate_antitone _ _ _ _ _ _ hm
  let B := plan Q none hD hD'
  let H := fun u => later W (some ∘ P) s t (admitted p s t n L u)
  have hH : Prefix.adapted H := fun u i =>
    later_measurable W i (some ∘ P) s t (admitted p s t n L u)
  have h₀ := mul_nonneg erase_nonneg hq
  have h₁ : erase*Q ≤ 1 := (mul_le_of_le_one_left hq erase_le).trans hq'
  have hs₀ : 1 ≤ s := by omega
  have hZ (u) : admitted p s t n L u ⊆ box (2*s) := Finset.filter_subset _ _
  refine Prefix.draw W (box (3*s)) (some ∘ P) (some a) B (box (2*s))
    (Choose.weight s) (fun z => target p z (L*t)) (Choose.limit s t n)
    h₀ none (debit_measurable W Q none hD (some ∘ P) s t)
    (time_measurable (some ∘ P) (erase*Q) t)
    (allowance_measurable (some ∘ P) (erase*Q) s t A) hH
    (fun z _ y _ hr he => debit_le W (some ∘ P) Q none D s t z y hr he)
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (fun u _ hr he => value_le (some ∘ P) hs₀ t (hZ u) h₁ hr he)
    (fun _ hr _ => allowance_le (some ∘ P) hs₀ t A h₁ hr) ?_ (fun _ => hk _)
  intro u y r hr he hg v hv
  have hc := ((gate_le d ε Q (some ∘ P) s t A).mp
    (show D (Function.update r none (Q none)) ≤ 0 from hg)).2
  have hi' : Set.InjOn (some ∘ P) (Weak.region s t : Set Site) :=
    fun _ ha _ hb he => hi ha hb (Option.some.inj he)
  refine final_stay W (some ∘ P) ht hs (hZ _) ha hr he h₁ hi' ?_ y v hv
  simpa only [clock,Function.comp_apply,Function.update_of_ne (Option.some_ne_none _),
    Pi.mul_apply,erase,one_mul] using hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay
end
