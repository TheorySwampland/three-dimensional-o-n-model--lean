module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detector

/-! The common letter period is a power of the short period.
Subtract the identity only after taking this power and changing
to the column coordinates on the short table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period
open Magnetic.Germ (sample)
open Magnetic.Print (scaled)
open Change (array)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open scoped Matrix

private theorem shift {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    {T W D : Matrix ι ι R} (h : T * W = W * (1+D)) :
    (T-1)*W = W*D := by
  rw [sub_mul,h,mul_add,mul_one,one_mul,add_sub_cancel_left]

variable {κ τ σ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {r : ℕ} {F : Frame κ} {H : Frame σ} {o : F.Tables} {p : H.Tables}
    {V V' : Family → ℝ} (s : F.Solvable τ N r o V)
    {η β : Wide} {Z : Fin r → MvPowerSeries (Fin r) ℝ} {M : ℕ}
    {X Y : Family → MvPowerSeries (Fin r) ℝ}
    {x : (Fin r → ℝ) → Space F H}
    (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = base F H o p η.val)
    (hxy : ∀ i, sample Z M (fun z => x z i) =
      reduce Z M (Sum.elim (scaled F X η.val) (scaled H Y η.val) i)) (hu : η.val ≤ β.val)

include hx hx₀ hxy hu in
omit [Nonempty κ] in
theorem period {A D : Matrix (Fin r) (Fin r) (Separated.Quotient Z M)} {l : ℕ}
    (h : ∀ y : (Fin r → ℝ) → Table.Map F.Tone, AnalyticAt ℝ y 0 → y 0 = F.slice o β.width →
      (∀ i, sample Z M (fun z => y z i) = reduce Z M (scaled F X β.val i)) →
      (1 + array Z M ((s.equationAt β).period ∘ y)) ^ l * A = A * (1 + D)) :
    array Z M (Joint.increment H s η β l ∘ x) * A = A * D := by
  let y := F.widen η.val β.val ∘ left ∘ x
  have hy : AnalyticAt ℝ y 0 := ((F.widen _ _).analyticAt _).comp ((left.analyticAt _).comp hx)
  have h₀ : y 0 = F.slice o β.width := by
    simp only [y,Function.comp_apply,hx₀,base,left_pair]
    exact F.slice_widen s.steady η β hu
  have ht := larger ((left.analyticAt _).comp hx) hu (components hxy).1
  have hh := shift (R := Separated.Quotient Z M) (h y hy h₀ ht)
  have he := increment Z M ((s.equationAt β).period_analytic.comp_of_eq hy h₀) l
  exact (congrArg (· * A) he).trans hh

include hx hx₀ hxy hu in
omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem wider (ho : Steady F.cost F.period_pos o V) (hp : Steady H.cost H.period_pos p V') :
    let y := widen F H η.val β.val ∘ x
    AnalyticAt ℝ y 0 ∧ y 0 = base F H o p β.val ∧
      ∀ i, sample Z M (fun z => y z i) =
        reduce Z M (Sum.elim (scaled F X β.val) (scaled H Y β.val) i) := by
  intro y
  have h₀ : y 0 = base F H o p β.val := by
    rw [show y 0 = widen _ _ _ _ (x 0) from rfl,hx₀,reference F H o p ho hp η.nonneg hu β.le_one]
  refine ⟨((widen _ _ _ _).analyticAt _).comp hx,h₀,?_⟩
  obtain ⟨hl,hr⟩ := both_larger hxy hx hu
  rintro (i|j)
  · simpa only [y,Function.comp_apply,left_apply,Sum.elim_inl] using hl i
  · simpa only [y,Function.comp_apply,right_apply,Sum.elim_inr] using hr j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc
