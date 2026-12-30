module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score.Refresh

/-! The face needs absolute continuity on a small neighborhood.
The predictions only need absolute continuity on the thick table.
No charged estimate of their joint approximation is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score

open Filter MeasureTheory Critical Uniqueness
open Wall (Pair vacuum rim)
open Wall.Separation (fieldMeasure Decision Annulus Clear)
open Wall.Separation.Patch
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {Q : FieldLaw 2} {h : Realizes ν S p u Q} {t : ℝ}
    {ι I : Type*} {l : Filter ι} {j : ι → ℕ} {g : Sheet h l j t I}
    {L B D H J T R : ι → Set Site} {ρ η : ι → Measure (SpinConfiguration 2)}
    {X Y Z : ι → Reading} {ε a b : ℝ}

open StatisticalMechanics.CenterPlane (observed_le measurable_observed)

theorem projected (hS : IsRawField S)
    (hx : ∀ i, Valid (X i)) (hs : Strong h l j t (fun _ => Set.univ) X)
    (hr : Recovers h l j t L D) :
    Strong h l j t D (fun i => predictOld (L i) (X i)) := by
  intro ε hε
  obtain ⟨F,hF⟩ := hs _ (half_pos hε)
  obtain ⟨G,hG⟩ := hr F _ (half_pos hε)
  refine ⟨G,?_⟩
  filter_upwards [hF,hG] with i hi hg
  have hv := lattice_valid h hS F (j i)
  exact ⟨hg.1,(triangle (predictOld_valid _ (hx i)) (predictOld_valid _ hv)
    (lattice_valid h hS G (j i))).trans_lt
      ((add_lt_add ((predict_contraction _ (hx i) hv).trans_lt hi.2) hg.2).trans_eq
        (add_halves ε))⟩

theorem supported (hS : IsRawField S)
    (hx : ∀ i, Valid (X i)) (hs : Strong h l j t (fun _ => Set.univ) X)
    (hr : Recovers h l j t L D) (hl : ∀ᶠ i in l, DependsOn (X i) (L i)) :
    Strong h l j t D X := by
  intro ε hε
  obtain ⟨G,hG⟩ := projected hS hx hs hr ε hε
  refine ⟨G,?_⟩
  filter_upwards [hG,hl] with i hi hl'
  have he := predictOld_eq (L i) (hx i)
  rw [condExp_of_stronglyMeasurable (observed_le _ _)
    (measurable_observed (hx i).1 hl').stronglyMeasurable ((hx i).int vacuum)] at he
  refine ⟨hi.1,lt_of_eq_of_lt ?_ hi.2⟩
  exact integral_congr_ae (he.mono fun σ hσ => congrArg (fun r => |r - G.lattice h (j i) σ|) hσ)

theorem both (hS : IsRawField S)
    (hx : ∀ i, Valid (X i)) (hs : Strong h l j t D X)
    (hl : ∀ᶠ i in l, DependsOn (X i) (D i))
    (hd : Dominates l D (fun _ => vacuum) η) :
    Both h l j t η X := by
  intro ε hε
  obtain ⟨d,hd',ht⟩ := hd _ hε
  obtain ⟨F,hF⟩ := hs _ (lt_min hε hd')
  refine ⟨F,?_⟩
  filter_upwards [hF,hl,ht] with i hi hl' hi'
  exact ⟨hi.2.trans_le (min_le_left ..),hi' _ ((hx i).gap (lattice_valid h hS F (j i)))
    (gap_on hl' hi.1) (hi.2.trans_le (min_le_right ..))⟩

variable [∀ i, IsFiniteMeasure (η i)]

theorem both_weight (hS : IsRawField S) (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i, Valid (X i)) (hs : Strong h l j t (fun _ => Set.univ) X)
    (hr : Recovers h l j t J R) (ht : Recovers h l j t T T)
    (hd : Dominates l T (fun _ => vacuum) η) :
    Both h l j t η (fun i => weight a b (T i) (J i) (X i)) := by
  let Y := fun i => predictOld (J i) (X i)
  have hy (i) : Valid (Y i) := predictOld_valid _ (hx i)
  have h₁ := projected hS hx hs ht
  have h₂ := projected hS hy (hr.strong hS hx hs) ht
  exact (threshold ha hb).combine hS
    (both hS (fun i => predictOld_valid _ (hx i)) h₁ (.of_forall fun _ => predictOld_on ..) hd)
    (both hS (fun i => predictOld_valid _ (hy i)) h₂ (.of_forall fun _ => predictOld_on ..) hd)
    (fun i => predictOld_valid _ (hx i)) (fun i => predictOld_valid _ (hy i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score
end
