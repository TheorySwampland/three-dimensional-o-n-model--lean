module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Sites.Forecast

/-! Both probabilities in the regularized inner coefficient are
forecasts of a common label. Their ratio has a magnetic reading
at every fixed positive regularization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner.Magnetic

open MeasureTheory Critical Filter UniqueCFT.Entropy
open Loop.Time.Light
open Equator.Plane (block)
open Equator.Plane.Bridge (Config)
open Recovery.Plane (Realization)
open Recovery.Separation.Transfer (Square)
open Entry (Head Rim head rim observe)
open Redraw (flag)
open Rows (Digits Strong)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable {I : Type} [DecidableEq I]

theorem given_unit {X U Y Z : Type} [Fintype X] [Fintype U] [DecidableEq U]
    {p : Table X U Y Z} (hp : ∀ w s, 0 ≤ p w s)
    (b : X × U → I) (u : U) (s : Y × Z) (i : I) :
    0 ≤ labelGiven p b u s i ∧ labelGiven p b u s i ≤ 1 := by
  have hr : 0 ≤ ringColumn p u s := Finset.sum_nonneg fun x _ => hp _ _
  have he : labelColumn p b u s i ≤ ringColumn p u s := by
    rw [labelColumn,Label.mass_tag]
    exact Finset.sum_le_sum fun x _ => by
      split_ifs
      · exact le_rfl
      · exact hp _ _
  exact ⟨div_nonneg (labelColumn_nonneg hp b u s i) hr,div_le_one_of_le₀ he hr⟩

private theorem scale_read (ν : ProbabilityMeasure Config)
    {A B C D : Finset Sweep.Site} (k : ℕ) (b : Head A C k → I)
    (r : ℝ) (i : I) (σ : Config) :
    labelScale (Sites.table ν A C B D k) b r (rim A C k σ) (Sites.outside C B D k σ) i =
      Real.sqrt (labelGiven (Sites.table ν A C B D k) b (rim A C k σ)
        (Sites.outside C B D k σ) i) / Real.sqrt (Rows.coin ν b i σ + r) := by
  have he : Reset.conditional (Clamp.row (Sites.table ν A C B D k)) =
      Clamp.kernel ν.toMeasure (head A C k) :=
    Clamp.kernel_eq ν.toMeasure (Entry.measurable_head A C k) (Sites.measurable_outside C B D k)
  rw [labelScale,Real.sqrt_div (given_unit (p := Sites.table ν A C B D k)
    (Sites.table_nonneg ν k) b _ _ i).1,Reset.labelMass,he]
  rfl

private theorem measurable_rings {A B C D : Finset Sweep.Site} {k : ℕ}
    (f : Rim A C k → Rim C B k × Rim B D k → ℝ) :
    Measurable (fun σ => f (rim A C k σ) (Sites.outside C B D k σ)) :=
  (measurable_of_countable (Function.uncurry f)).comp (Sites.measurable_fullRecord A C B D k)

variable {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {μ : FieldLaw 2} {ν : ProbabilityMeasure Config} {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {F : ℕ → Config → Field 2} (r : Realization ρ ν.toMeasure μ π g F)
    {j : ι → ℕ} {V : Ultrafilter ι} (hj : Tendsto j V atTop)
    {A C B D : Rows.Sites} {k : ℕ → ℕ} {L : Field 2 → I}
    {b : ∀ n, Head (A n) (C n) (k n) → I}
    (hAC : ∀ n, A n ⊆ C n) (hCB : ∀ n, C n ⊆ B n) (hBD : ∀ n, B n ⊆ D n)

include r hj hAC hCB hBD in
set_option maxHeartbeats 600000 in
theorem scale_signal (hL : ∀ i, MeasurableSet (L ⁻¹' {i}))
    (hs : Strong (A := A) (P := C) (k := k) ρ π g L b)
    (hC : Digits ρ ν μ π g (fun n => C n \ A n) k)
    (hD : Digits ρ ν μ π g (fun n => D n \ A n) k)
    {u : ℝ} (hu : 0 < u) (i : I) :
    Multiply.Signal ρ μ π g j V (fun p σ =>
      let n := j p
      labelScale (Sites.table ν (A n) (C n) (B n) (D n) (k n)) (b n) u
        (rim (A n) (C n) (k n) σ) (Sites.outside (C n) (B n) (D n) (k n) σ) i) := by
  let q (n : ℕ) := Sites.table ν (A n) (C n) (B n) (D n) (k n)
  let χ (p : ι) (σ : Config) :=
    let n := j p
    labelGiven (q n) (b n) (rim (A n) (C n) (k n) σ)
      (Sites.outside (C n) (B n) (D n) (k n) σ) i
  have hb (p : ι) (σ : Config) : 0 ≤ χ p σ ∧ χ p σ ≤ 1 :=
    given_unit (p := q (j p)) (Sites.table_nonneg ν _) (b (j p)) _ _ i
  have hχ : Multiply.Signal ρ μ π g j V χ := by
    refine hD.forecast r hj (hs.signal r hj hL i) ?_ hb (fun p =>
      Sites.labelGiven_forecast ν (k (j p)) (hAC (j p)) (hCB (j p)) (hBD (j p)) (b (j p)) i)
    intro p
    let n := j p
    exact measurable_rings (A := A n) (C := C n) (B := B n) (D := D n) (k := k n)
      (fun u s => labelGiven (q n) (b n) u s i)
  have hs' := hχ.sqrt r.mesh r.field (fun p σ => (hb p σ).1)
  have h := hs'.div_sqrt (hs.mass r hj hL hC i) r.mesh r.field
    (fun p σ => (Rows.coin_unit ν (b (j p)) i σ).1) hu
  convert h using 1
  funext p σ
  exact scale_read ν (B := B (j p)) (D := D (j p)) (k (j p)) (b (j p)) u i σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner.Magnetic
end
