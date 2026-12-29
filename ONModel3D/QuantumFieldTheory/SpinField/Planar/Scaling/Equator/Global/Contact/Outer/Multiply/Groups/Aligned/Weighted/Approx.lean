module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Prediction.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Label.Ambient
import Mathlib.Tactic.Linarith

/-! Two locally recovered labels approximate joint magnetic weights by a finite family of
strong right-hand readings selected by the left-hand label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Critical Filter MeasureTheory
open Plane.Bridge (Config)
open Recovery.Plane (Realization)
open Recovery.Plane.Contact (sampledInformation)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Strong.Mesh (field)
open Recovery.Separation.Transfer (Square)
open Recovery.Relay.Label (clip clip_nonneg clip_le_one clip_eq)
open scoped Topology

theorem abs_sub_clip_le {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (y : ℝ) :
    |x - clip y| ≤ |x - y| := by
  by_cases hl : y ≤ 0
  · rw [clip,min_eq_right (hl.trans zero_le_one),max_eq_left hl,sub_zero,abs_of_nonneg hx.1]
    exact (show x ≤ x - y by linarith).trans (le_abs_self _)
  by_cases hu : 1 ≤ y
  · rw [clip,min_eq_left hu,max_eq_right zero_le_one,abs_of_nonpos (sub_nonpos.mpr hx.2)]
    exact (neg_le_neg (sub_le_sub_left hu _)).trans (neg_le_abs _)
  rw [clip_eq (le_of_not_ge hl) (le_of_not_ge hu)]

/-- Read a joint magnetic weight using one finite label on the left and a finite family
of strongly recovering right-hand functions. -/
theorem rectangleRecord_split {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {ν : ProbabilityMeasure Config}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π g (fun n => field S z (a n))) (hi : Expands r)
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) {w : Field 2 → ℝ}
    (hwm : Measurable[rectangleRecord μ U ⊔ rectangleRecord μ V] w)
    (hwb : ∀ φ, 0 ≤ w φ ∧ w φ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (A : ℕ → Config → Fin k) (B : Fin k → ℕ → Config → ℝ)
      (b : Fin k → Field 2 → ℝ),
      (∀ n i, MeasurableSet[sampledInformation (a n) U] (A n ⁻¹' {i})) ∧
      (∀ i n, Measurable[sampledInformation (a n) V] (B i n)) ∧
      (∀ i, Measurable (b i)) ∧ (∀ i n x, 0 ≤ B i n x ∧ B i n x ≤ 1) ∧
      (∀ i, Square ρ (fun n => B i n ∘ π n) (b i ∘ g)) ∧
      ∀ᶠ n in atTop, (∫ x, |B (A n (π n x)) n (π n x) - w (g x)| ∂ρ) < ε := by
  have hJ := sup_le (rectangleRecord_le μ U) (rectangleRecord_le μ V)
  have hw : Measurable w := hwm.mono hJ le_rfl
  have hwi : Integrable w μ.toMeasure := (mem_unit hw hwb).integrable one_le_two
  obtain ⟨L,R,q,hq⟩ := Redraw.label_family_of_le (μ := μ.toMeasure) hJ
    (f := fun _ : Unit => w) (fun _ => hwm) (fun _ => hwi) (half_pos hε)
  let C (p : Fin L.size × Fin R.size) := clip (q () p)
  have hCb (p : Fin L.size × Fin R.size) : 0 ≤ C p ∧ C p ≤ 1 :=
    ⟨clip_nonneg _,clip_le_one _⟩
  obtain ⟨A,hA,hS⟩ := rectangleRecord_label r hi hU L.measurable_fiber
  obtain ⟨D,hD,hT⟩ := rectangleRecord_label r hi hV R.measurable_fiber
  let B (i : Fin L.size) (n : ℕ) (σ : Config) := C (i,D n σ)
  let b (i : Fin L.size) (φ : Field 2) := C (i,R.read φ)
  have hDL (n : ℕ) : Measurable[sampledInformation (a n) V] (D n) := by
    let _ : MeasurableSpace Config := sampledInformation (a n) V
    exact measurable_to_countable' (hD n)
  have hDA (n : ℕ) : Measurable (D n) := (hDL n).mono (Recovery.Cell.information_le _) le_rfl
  have hLA : Measurable L.read :=
    measurable_to_countable' fun i => rectangleRecord_le μ U _ (L.measurable_fiber i)
  have hRA : Measurable R.read :=
    measurable_to_countable' fun i => rectangleRecord_le μ V _ (R.measurable_fiber i)
  have hb (i : Fin L.size) : Measurable (b i) :=
    (measurable_of_countable fun v => C (i,v)).comp hRA
  have hCm : Measurable (fun φ => C (L.read φ,R.read φ)) :=
    (measurable_of_countable C).comp (hLA.prodMk hRA)
  have hqm : Measurable (fun φ => q () (L.read φ,R.read φ)) :=
    (measurable_of_countable (q ())).comp (hLA.prodMk hRA)
  have hCi : Integrable (fun φ => C (L.read φ,R.read φ)) μ.toMeasure :=
    (mem_unit hCm fun φ => hCb _).integrable one_le_two
  have hqi : Integrable (fun φ => q () (L.read φ,R.read φ)) μ.toMeasure :=
    Integrable.of_bound hqm.aestronglyMeasurable (∑ p, ‖q () p‖)
      (.of_forall fun φ => Finset.single_le_sum (fun p _ => norm_nonneg (q () p)) (Finset.mem_univ _))
  have hstat : (∫ x, |C (L.read (g x),R.read (g x)) - w (g x)| ∂ρ) < ε / 2 := by
    have hq' : (∫ φ, |w φ - q () (L.read φ,R.read φ)| ∂μ.toMeasure) < ε / 2 := by
      simpa using hq
    rw [show (∫ x, |C (L.read (g x),R.read (g x)) - w (g x)| ∂ρ) =
        ∫ φ, |C (L.read φ,R.read φ) - w φ| ∂μ.toMeasure by
      rw [← r.field.map_eq]
      exact (integral_map_of_stronglyMeasurable r.field.measurable
        (f := fun φ => |C (L.read φ,R.read φ) - w φ|) (hCm.sub hw).abs.stronglyMeasurable).symm]
    refine lt_of_le_of_lt (integral_mono (hCi.sub hwi).abs (hwi.sub hqi).abs fun φ => ?_) hq'
    exact (abs_sub_comm _ _).le.trans (abs_sub_clip_le (hwb φ) _)
  have hVanish := Redraw.label_vanishes hS hT C
  refine ⟨L.size,A,B,b,hA,fun i n => (measurable_of_countable fun v => C (i,v)).comp (hDL n),
    hb,fun i n σ => hCb _,fun i => ?_,?_⟩
  · exact square_eval (hRA.comp r.field.measurable)
      (fun n => (hDA n).comp (r.mesh n).measurable) hT (fun v => hCb (i,v))
  filter_upwards [hVanish.2.eventually_lt_const (half_pos hε)] with n hn
  have hi₁ := hVanish.1 n
  have hi₂ : Integrable (fun x => C (L.read (g x),R.read (g x)) - w (g x)) ρ :=
    r.field.integrable_comp_of_integrable (hCi.sub hwi)
  have he := integral_mono (hi₁.add hi₂).abs (hi₁.abs.add hi₂.abs) fun x =>
    abs_add_le ((fun x => C (A n (π n x),D n (π n x)) - C (L.read (g x),R.read (g x))) x)
      ((fun x => C (L.read (g x),R.read (g x)) - w (g x)) x)
  rw [integral_add' hi₁.abs hi₂.abs] at he
  have heq (x : Ξ) :
      (C (A n (π n x),D n (π n x)) - C (L.read (g x),R.read (g x))) +
        (C (L.read (g x),R.read (g x)) - w (g x)) =
      B (A n (π n x)) n (π n x) - w (g x) := by unfold B; ring
  simp only [Pi.add_apply,heq] at he
  linarith only [he,hn,hstat]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
