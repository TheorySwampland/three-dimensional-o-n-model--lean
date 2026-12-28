module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Localize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Mixture

/-! Removing the part of a wall not needed by a magnetic record.
The two angular readings of the record are compared under each
compatible charge, with a separate common neighborhood for each. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ I : Type*} [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {l : Filter ι} {j : ι → ℕ} {t : ℝ} {B D : ι → Set Site}
  {h : Realizes ν S p u Q} {g : I → Annulus t} {b : (I → ℝ) → Γ} {L : ι → Spin → Γ}

variable {H J : ι → Set Site}
  {Λ : Type*} [Countable Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
  {w : ProbabilityMeasure Λ} {V : ι → Λ → ProbabilityMeasure Spin}

theorem Access.erase (ha : Access h l j H g b) (hd : Access h l j D g b)
    (hb : Measurable b) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j l atTop) (he : ∀ᶠ i in l, D i ∩ H i ⊆ J i)
    (hu : ∀ a, ∃ U, Localized h l j U g b ∧
      Dominates l (fun i => H i ∪ U i) (fun _ => vacuum) (fun i => (V i a).toMeasure) ∧
      Dominates l (fun i => D i ∪ U i) (fun _ => vacuum) (fun i => (V i a).toMeasure))
    (hm : Dominates l (fun i => H i ∪ D i)
      (fun i => mix w (V i)) (fun i => replaced (H i) (J i))) :
    Access h l j J g b := by
  obtain ⟨L,hl,hL⟩ := ha.table hb hν hS hj
  obtain ⟨M,hM,hM'⟩ := hd.table hb hν hS hj
  intro k ε hε
  let X := entry L k
  let Y := entry M k
  have hx : ∀ i, Valid (X i) := hL.valid k
  have hy : ∀ i, Valid (Y i) := hM'.valid k
  have hx' := Table.on_patch hl k
  have hy' := Table.on_patch hM k
  have ht : Tendsto (fun i => loss (replaced (H i) (J i)) (X i) (Y i)) l (𝓝 0) := by
    refine hm.transfer (fun i => (hx i).gap (hy i)) (fun i => gap_on
      ((hx' i).mono Set.subset_union_left) ((hy' i).mono Set.subset_union_right)) ?_
    refine mix_limit w (fun i => (hx i).gap (hy i)) fun a => ?_
    obtain ⟨U,hs,h₁,h₂⟩ := hu a
    exact hL.coincide hM' hν hS hj hl hM hs h₁ h₂ k
  obtain ⟨F,hF⟩ := Decision.event (μ := record g Q) (hb (measurableSet_singleton k)) (half_pos hε)
  refine ⟨F,fun i => predictOld (J i) (Y i),hF.trans (half_lt_self hε),
    fun i => predictOld_valid _ (hy i),fun i => predictOld_on _ _,?_⟩
  filter_upwards [he,ht.eventually_lt_const (half_pos hε),
    (hL.cost hν hS hj k F).eventually_lt_const hF] with i hi h₁ h₂
  refine (triangle (lattice_valid h hS _ _) (hx i) (predictOld_valid _ (hy i))).trans_lt ?_
  rw [loss_symm _ _ (X i)]
  exact (add_lt_add h₂ ((redraw_loss (hx i) (hy i) (hx' i) (hy' i) hi).trans_lt h₁)).trans_eq
    (add_halves ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
