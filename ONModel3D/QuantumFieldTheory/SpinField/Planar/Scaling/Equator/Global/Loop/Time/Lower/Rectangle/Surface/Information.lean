module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.InformationCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Generation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Restrict
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Separated
import Mathlib.Topology.MetricSpace.Thickening

/-! Finite information between a bounded open region and the commutant
of a larger open region containing its closure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface

open Set Filter Metric Real MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord.Algebra (FiniteInfo)
open Light (Patch Index)
open Light.Plane (localNet origin realize samplePoint)
open Light.Recover
open NonGaussian (betaChi)
open scoped Topology

private theorem sample_distance (t : ℕ → ℝ) (i : ℕ) (x y : Sweep.Site) :
    exp (t i) * ‖samplePoint t i x - samplePoint t i y‖ =
      ‖position (1,0) x - position (1,0) y‖ := by
  rw [samplePoint,samplePoint,← smul_sub,norm_smul,Real.norm_of_nonneg (exp_pos _).le,
    ← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  simp [position]

theorem finite {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop)
    (hgen : Generation hν hV ht) (hl : ExteriorTest hν hV ht)
    {A B : Set ℂ} (ha : IsOpen A) (hA : Sweep.Window A) (hb : IsOpen B) (hAB : closure A ⊆ B) :
    FiniteInfo (origin hν hV ht) (localNet hν hV ht A) (localNet hν hV ht B).commutant := by
  obtain ⟨r,hr,hsub⟩ := hA.bounded.isCompact_closure.exists_cthickening_subset_open hb hAB
  let D := thickening r (closure A)
  have hd : IsOpen D := isOpen_thickening
  have hD : Sweep.Window D := ⟨hd.measurableSet,hA.bounded.isCompact_closure.isBounded.thickening⟩
  have hAD : closure A ⊆ D := self_subset_thickening hr _
  have hDB : closure D ⊆ B := (closure_thickening_subset_cthickening r _).trans hsub
  let ω : ℕ → Circle × ℂ := fun _ => (1,0)
  let P := Contact.test t ω A
  let Q := outside (Contact.test t ω D)
  have hPQ : ∀ᶠ p : Index in V, P p.1 p.2.1 ∪ Q p.1 p.2.1 ⊆ Plane.layer p.2.1 := by
    refine (Light.eventually_mesh.mpr ?_).filter_mono hV
    apply Eventually.of_forall
    intro i
    filter_upwards [Plane.Limit.eventually_layer (P i 0)] with n hn
    exact .of_forall fun _ => Finset.union_subset hn Finset.sdiff_subset
  have hPfit : ∀ᶠ p in V, P.bits p ⊆ Patch.total p := hPQ.mono fun _ hp =>
    Plane.block_mono le_rfl (Finset.subset_union_left.trans hp)
  have hQfit : ∀ᶠ p in V, (P.remove Q).bits p ⊆ Patch.total p :=
    hPQ.mono fun _ hp => Finset.subset_union_right.trans (P.fits Q hp)
  have hwest : Localized V (realize hν hV ht) P (localNet hν hV ht A) :=
    hl.localized ha hA hPfit (.of_forall fun _ => Finset.Subset.refl _)
  have heast : Localized V (realize hν hV ht) (P.remove Q) (localNet hν hV ht B).commutant := by
    intro Y hY
    rw [VonNeumannAlgebra.commutant_commutant,Light.Plane.realize_observe]
    apply hgen.mem hb _ (remote_on hY hQfit)
    refine ⟨closure D,hD.bounded.isCompact_closure,hDB,.of_forall ?_⟩
    intro p x hx
    have hLayer := (Finset.mem_sdiff.mp hx).1
    have hVisible := (Finset.mem_sdiff.mp hx).2
    apply subset_closure
    by_contra h
    have hQ : x ∈ Q p.1 p.2.1 := Finset.mem_sdiff.mpr
      ⟨hLayer,fun hx' => h ((fixed_test hD _ _ _).mp hx')⟩
    have hxP : x ∉ P p.1 p.2.1 :=
      fun hx' => h (hAD (subset_closure ((fixed_test hA _ _ _).mp hx')))
    exact hVisible (Finset.mem_sdiff.mpr ⟨hQ,hxP⟩)
  have hstrong := Light.Recover.strong_mesh hPQ hV (Light.Plane.realize_origin hν hV ht) hwest heast
  obtain ⟨d,hd',hgap⟩ := lattice_gap hA hd.isClosed_compl
    (Set.disjoint_left.mpr fun _ hx hy => hy (hAD hx))
  obtain ⟨K,hK⟩ := Contact.size t ω hA
  have hremote : ∀ᶠ i in U, ∀ᶠ n in atTop, Q i n ⊆ Plane.layer n ∧
      ∀ x ∈ P i 0, ∀ y ∈ Q i n, exp (t i)*d ≤ ‖position (ω i) x - position (ω i) y‖ := by
    refine .of_forall fun i => .of_forall fun n => ⟨Finset.sdiff_subset,?_⟩
    intro x hx y hy
    change exp (t i)*d ≤ ‖position (1,0) x - position (1,0) y‖
    rw [← sample_distance t i]
    apply mul_le_mul_of_nonneg_left _ (exp_pos (t i)).le
    exact hgap _ ((fixed_test hA _ _ _).mp hx) _
      (fun hm => (Finset.mem_sdiff.mp hy).2 ((fixed_test hD _ _ _).mpr hm))
  obtain ⟨C,hC⟩ := cost_of_gap (Q := Q) (tendsto_exp_atTop.comp ht) hd' ω (.of_forall hK) hremote
  exact hstrong.finite (Patch.positive _ _) (Patch.normalized _ _)
    (Light.Plane.origin_norm hν hV ht) (hC.filter_mono hV)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface
end
