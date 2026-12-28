module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Network

/-! Pull the magnetic record of a physical region back to the
true spins in that region. Applying this to all chamber complements
gives an angular representative on the separating wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ I : Type*} [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {l : Filter ι} {j : ι → ℕ} {t : ℝ} {B D : ι → Set Site}
  {h : Realizes ν S p u Q} {g : I → Annulus t} {b : (I → ℝ) → Γ} {L : ι → Spin → Γ}
open Recovery.Smooth QFTInfra.Foundation
open Recovery (location)

variable {U : Set (Point 2)}

omit [Countable Γ] in
theorem Seen.access (ha : Seen Q U (b ∘ readings g)) (hb : Measurable b)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hs : ∀ᶠ i in l, location (Window.mesh h (j i)) ⁻¹' U ⊆ D i) :
    Access h l j D g b := by
  refine Access.mono ?_ hs
  intro k ε hε
  obtain ⟨F,hF⟩ := Decision.event (μ := record g Q)
    (hb (measurableSet_singleton k)) (half_pos hε)
  obtain ⟨G,hG⟩ := ha.event k (half_pos hε)
  refine ⟨F,fun i => outside h G (j i),hF.trans (half_lt_self hε),
    fun i => outside_valid h hS G _,fun i => outside_scope h hS G _,?_⟩
  refine (outside_limit h hν hS hj g F G).eventually_lt_const ?_
  let E := {ω | b (readings g ω) = k}
  let X := fun ω => F.read (readings g ω)
  let Y := fun ω => G.read (Exterior.record U ω)
  have he : MeasurableSet E := (hb.comp (record_measurable g)) (measurableSet_singleton k)
  have hm : Integrable (E.indicator (fun _ => (1:ℝ))) Q.toMeasure :=
    (integrable_const _).indicator he
  have hx : Integrable X Q.toMeasure :=
    .of_bound (F.measurable.comp (record_measurable g)).aestronglyMeasurable 1
      (.of_forall fun ω => (Real.norm_of_nonneg (F.bound _).1).trans_le (F.bound _).2)
  have hy : Integrable Y Q.toMeasure :=
    .of_bound (G.measurable.comp (Exterior.measurable_record U)).aestronglyMeasurable 1
      (.of_forall fun ω => (Real.norm_of_nonneg (G.bound _).1).trans_le (G.bound _).2)
  have h₁ : Integrable (fun ω => |E.indicator 1 ω - X ω|) Q.toMeasure := (hm.sub hx).abs
  have h₂ : Integrable (fun ω => |E.indicator 1 ω - Y ω|) Q.toMeasure := (hm.sub hy).abs
  have hu := integral_mono (hx.sub hy).abs (h₁.add h₂) fun ω => by
    change |X ω - Y ω| ≤ |E.indicator 1 ω - X ω| + |E.indicator 1 ω - Y ω|
    rw [abs_sub_comm _ (X ω)]
    exact abs_sub_le ..
  rw [integral_add' h₁ h₂] at hu
  change chargeCost (record g Q) b k F < ε / 2 at hF
  rw [chargeCost_eq hb] at hF
  exact hu.trans_lt ((add_lt_add hF hG).trans_eq (add_halves ε))

theorem Seen.network {K : Type*} {s : Finset K} {A : K → ι → Finset Site}
    (ha : Seen Q U (b ∘ readings g)) (hb : Measurable b)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (he : ∀ k ∈ s, ∃ V, Seen Q V (b ∘ readings g) ∧
      ∀ᶠ i in l, location (Window.mesh h (j i)) ⁻¹' V ⊆ (A k i : Set Site)ᶜ)
    (hr : ∀ k ∈ s, ∀ᶠ i in l, (rim (A k i) : Set Site) ⊆ B i)
    (hd : ∀ᶠ i in l, ∀ x ∈ location (Window.mesh h (j i)) ⁻¹' U, x ∉ B i →
      ∃ k ∈ s, x ∈ A k i) :
    Access h l j B g b := by
  have ht := ha.access (h := h) hb hν hS hj (.of_forall fun i => Set.Subset.rfl)
  refine ht.network hb hν hS hj (fun k hk => ?_) hr hd
  obtain ⟨V,hv,hi⟩ := he k hk
  exact hv.access hb hν hS hj hi

/-- One ordinary closed wall needs just an interior and an exterior
magnetic expression, both of the same label. -/
theorem Seen.wall {A : ι → Finset Site} {V : Set (Point 2)}
    (ha : Seen Q U (b ∘ readings g)) (hc : Seen Q V (b ∘ readings g)) (hb : Measurable b)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hi : ∀ᶠ i in l, location (Window.mesh h (j i)) ⁻¹' U ⊆ (A i : Set Site))
    (he : ∀ᶠ i in l, location (Window.mesh h (j i)) ⁻¹' V ⊆ (A i : Set Site)ᶜ) :
    Access h l j (fun i => (rim (A i) : Set Site)) g b := by
  have ht := (ha.access hb hν hS hj hi).chamber (hc.access hb hν hS hj he) hb hν hS hj
  exact ht.mono (.of_forall fun _ => by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
