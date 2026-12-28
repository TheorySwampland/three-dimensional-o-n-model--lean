module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Refresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Localize

/-! Read a magnetic event on the thin wall network by erasing one
finite chamber at a time. Each chamber only needs an exterior reading
of the same event, and their outer rims must lie on the network. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ I : Type*} [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {l : Filter ι} {j : ι → ℕ} {t : ℝ} {B D : ι → Set Site}
  {h : Realizes ν S p u Q} {g : I → Annulus t} {b : (I → ℝ) → Γ} {L : ι → Spin → Γ}

omit [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] in
theorem Access.mono (ha : Access h l j D g b) (he : ∀ᶠ i in l, D i ⊆ B i) :
    Access h l j B g b := by
  intro k ε hε
  obtain ⟨F,Y,hF,hy,hd,ht⟩ := ha k ε hε
  let Z := fun i => if D i ⊆ B i then Y i else (0 : Reading)
  refine ⟨F,Z,hF,fun i => ?_,fun i => ?_,?_⟩
  · unfold Z
    split
    · exact hy i
    exact ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  · unfold Z
    split
    · exact (hd i).mono (by assumption)
    exact fun _ _ _ => rfl
  filter_upwards [he,ht] with i hi hi'
  simpa only [Z,ite_eq_left hi] using hi'

theorem Access.chamber {A : ι → Finset Site} (ha : Access h l j D g b)
    (he : Access h l j (fun i => (A i : Set Site)ᶜ) g b)
    (hb : Measurable b) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j l atTop) :
    Access h l j (fun i => (D i \ (A i : Set Site)) ∪ (rim (A i) : Set Site)) g b := by
  obtain ⟨L,hl,hL⟩ := ha.table hb hν hS hj
  obtain ⟨M,hm,hM⟩ := he.table hb hν hS hj
  intro k ε hε
  obtain ⟨F,hF⟩ := Decision.event (μ := record g Q) (hb (measurableSet_singleton k))
    (show 0 < ε/3 by positivity)
  let Y := fun i => refresh (A i) (entry L k i)
  have hy (i) : Valid (Y i) := refresh_valid _ (hL.valid _ _)
  refine ⟨F,Y,hF.trans (by linarith only [hε]),hy,
    fun i => refresh_scope _ (hL.valid k i) (Table.on_patch hl k i),?_⟩
  filter_upwards [(hL.cost hν hS hj k F).eventually_lt_const hF,
    (hM.cost hν hS hj k F).eventually_lt_const hF] with i hi hi'
  have hx := lattice_valid h hS (F.pull g) (j i)
  have hv := hM.valid k i
  have hu := hL.valid k i
  have hc := refresh_contract (A i) hv hu
  rw [refresh_fixed hv (Table.on_patch hm k i)] at hc
  have hh := (triangle (μ := vacuum) hx hv (hy i)).trans (add_le_add le_rfl
    (hc.trans (triangle hv hx hu)))
  rw [loss_symm _ _ (entry M k i),loss_symm _ _ (entry L k i)] at hh
  exact hh.trans_lt (by linarith only [hi,hi'])

variable {K : Type*} {s : Finset K} {A : K → ι → Finset Site}

theorem Access.network (ha : Access h l j D g b) (hb : Measurable b)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (he : ∀ k ∈ s, Access h l j (fun i => (A k i : Set Site)ᶜ) g b)
    (hr : ∀ k ∈ s, ∀ᶠ i in l, (rim (A k i) : Set Site) ⊆ B i)
    (hd : ∀ᶠ i in l, ∀ x ∈ D i, x ∉ B i → ∃ k ∈ s, x ∈ A k i) :
    Access h l j B g b := by
  induction s using Finset.induction_on generalizing D with
  | empty =>
    refine ha.mono (hd.mono fun i hi x hx => ?_)
    by_contra hn
    simpa using hi x hx hn
  | @insert k s _ ih =>
    have h₁ := ha.chamber (he k (Finset.mem_insert_self ..)) hb hν hS hj
    refine ih h₁ (fun a hs => he a (Finset.mem_insert_of_mem hs))
      (fun a hs => hr a (Finset.mem_insert_of_mem hs)) ?_
    filter_upwards [hr k (Finset.mem_insert_self ..),hd] with i hi hi' x hx hn
    rcases hx with ⟨hx,hx'⟩ | hx
    · obtain ⟨a,ha,he'⟩ := hi' x hx hn
      rcases Finset.mem_insert.mp ha with rfl | hs
      · exact (hx' he').elim
      exact ⟨a,hs,he'⟩
    exact (hn (hi hx)).elim

/-- The input is now only magnetic readings in the complements of the
open chambers, including the exterior chamber complementary to D. -/
theorem Localized.network (ha : Localized h l j D g b) (hb : Measurable b)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (he : ∀ k ∈ s, Localized h l j (fun i => (A k i : Set Site)ᶜ) g b)
    (hr : ∀ k ∈ s, ∀ᶠ i in l, (rim (A k i) : Set Site) ⊆ B i)
    (hd : ∀ᶠ i in l, ∀ x ∈ D i, x ∉ B i → ∃ k ∈ s, x ∈ A k i) :
    Access h l j B g b :=
  (ha.access hS).network hb hν hS hj (fun k hk => (he k hk).access hS) hr hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
