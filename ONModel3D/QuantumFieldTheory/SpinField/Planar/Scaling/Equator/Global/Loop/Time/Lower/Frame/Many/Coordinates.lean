module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Many.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Drawing
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Push
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cut

/-! Physical coordinates of a whole family of holes, obtained from its two-hole charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory Filter ProbabilityTheory
open Critical
open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Arm.Product (Chart Code Records multiplier)

variable {ι : Type} [Fintype ι] {μ : FieldLaw 2}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A physical conditional chart for a family of holes. One-slot events commute
with every other hole, and each unread hole gives equivalent refreshments. -/
structure Many (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (D : VonNeumannAlgebra H)
    (j : space μ →ₗᵢ[ℂ] H) (h : ι → Set ℂ) where
  K : Codes μ h
  E : Set (Code × (ι → Code))
  measurable : MeasurableSet E
  e : Planar.Recovery.Plane.Arm.Product.Coordinates (K.chart E measurable) Ω j
  multipliers : e.In D
  restricts : ∀ (S : Set (Code × (ι → Code))) (hS : MeasurableSet S),
    Restricts j (K.read ⁻¹' S) (e.U.conjStarAlgEquiv (Planar.Recovery.Plane.Arm.Product.cut (K.chart E measurable).law S hS))
  remote : ∀ {k l : ι}, k ≠ l → ∀ (t : Set (Code × Code)) (ht : MeasurableSet t),
    e.U.conjStarAlgEquiv ((K.chart E measurable).side k t ht) ∈ (M (h l)).commutant
  omission : ∀ [DecidableEq ι], (K.chart E measurable).Omission (μ.toMeasure.map K.read)

variable {h : ι → Set ℂ} {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}
    {j : space μ →ₗᵢ[ℂ] H}

private theorem transfer {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y}
    {κ : Measure Z} {φ : Y → Z} (hφ : Measurable φ) (hac : κ ≪ ν.map φ) (hca : ν.map φ ≪ κ)
    (f : Lp ℂ 2 κ) {p : Z → ℂ → Prop} (hp : MeasurableSet {z : Z × ℂ | p z.1 z.2}) :
    (∀ᵐ y ∂ν, p (φ y) (f (φ y))) ↔ ∀ᵐ z ∂κ, p z (f z) := by
  let g := (Lp.aestronglyMeasurable f).mk f
  have hg : Measurable g := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hfg : ⇑f =ᵐ[κ] g := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hs : MeasurableSet {z | p z (g z)} := (measurable_id.prodMk hg) hp
  have h₁ : (∀ᵐ y ∂ν, p (φ y) (f (φ y))) ↔ ∀ᵐ y ∂ν, p (φ y) (g (φ y)) := by
    refine eventually_congr ?_
    filter_upwards [ae_of_ae_map hφ.aemeasurable (hca.ae_eq hfg)] with y hy
    rw [hy]
  have h₂ : (∀ᵐ z ∂κ, p z (f z)) ↔ ∀ᵐ z ∂κ, p z (g z) := by
    refine eventually_congr ?_
    filter_upwards [hfg] with z hz
    rw [hz]
  rw [h₁,h₂,← ae_map_iff hφ.aemeasurable hs]
  exact ⟨fun hh => hac.ae_le hh,fun hh => hca.ae_le hh⟩

/-- Two-hole charts for every hole against the union of the others give a
physical chart for the whole family. -/
theorem exists_many [dι : DecidableEq ι] [Nontrivial ι] (s : Sector Ω M D j)
    (hopen : ∀ i, IsOpen (h i)) (hne : ∀ i, (h i).Nonempty)
    (hdis : Pairwise fun i k => Disjoint (closure (h i)) (closure (h k)))
    (P : ∀ i, Pairing Ω M D j (h i) (others h i)) : Nonempty (Many Ω M D j h) := by
  obtain ⟨K⟩ := exists_codes μ h
  obtain ⟨i,_⟩ := exists_pair_ne ι
  let q₀ := K.chart ∅ MeasurableSet.empty
  obtain ⟨r',hc',hr'⟩ := exists_inverse s hdis (P i) K q₀
  let E := r'.map ⁻¹' (P i).q.event
  have hE : MeasurableSet E := r'.measurable_map (P i).q.measurable
  let q := K.chart E hE
  choose r hc hr using fun k => (P k).exists_records s K q
  let φ := (r i).map
  have hφ : Measurable φ := (r i).measurable_map
  have hinv : ∀ᵐ z ∂(P i).q.law, r'.map (φ z) = z := inverse_ae (P i) K (r i) r' (hr i) hr'
  have hlaw (S : Set (Code × (ι → Code))) (hS : MeasurableSet S) :
      (P i).q.law (φ ⁻¹' S) = 0 ↔ q.law S = 0 := chart_law hopen hne s P K r hc hr i S hS
  have hac : q.law ≪ (P i).q.law.map φ := Measure.AbsolutelyContinuous.mk fun S hS hz => by
    rw [Measure.map_apply hφ hS] at hz
    exact (hlaw S hS).mp hz
  have hca : (P i).q.law.map φ ≪ q.law := Measure.AbsolutelyContinuous.mk fun S hS hz => by
    rw [Measure.map_apply hφ hS]
    exact (hlaw S hS).mpr hz
  obtain ⟨V,hV,hVz⟩ := exists_push hφ r'.measurable_map hinv hac hca
  let W := V.trans (P i).e.U
  have hevent : ∀ᵐ z ∂(P i).q.law, φ z ∈ E ↔ z ∈ (P i).q.event := by
    filter_upwards [hinv] with z hz
    change r'.map (φ z) ∈ (P i).q.event ↔ _
    rw [hz]
  let e : Planar.Recovery.Plane.Arm.Product.Coordinates q Ω j :=
    { U := W
      vacuum := by
        have hp : MeasurableSet {z : (Code × (ι → Code)) × ℂ | z.2 ≠ 0 ↔ z.1 ∈ E} := by
          have h₁ : MeasurableSet {z : (Code × (ι → Code)) × ℂ | z.2 = 0} :=
            measurable_snd (measurableSet_singleton 0)
          exact h₁.compl.iff (measurable_fst hE)
        refine (transfer hφ hac hca (W.symm Ω) (p := fun z x => x ≠ 0 ↔ z ∈ E) hp).mp ?_
        have hw : V (W.symm Ω) = (P i).e.U.symm Ω := V.apply_symm_apply _
        filter_upwards [hVz (W.symm Ω),(P i).e.vacuum,hevent] with z h₁ h₂ h₃
        rw [hw] at h₁
        exact h₁.symm.trans (h₂.trans h₃.symm)
      support := fun f => by
        have hp : MeasurableSet {z : (Code × (ι → Code)) × ℂ | z.1 ∉ E → z.2 = 0} := by
          have h₁ : MeasurableSet {z : (Code × (ι → Code)) × ℂ | z.2 = 0} :=
            measurable_snd (measurableSet_singleton 0)
          exact (measurable_fst hE).compl.imp h₁
        refine ((P i).e.support (V f)).trans ?_
        refine Iff.trans ?_ (transfer hφ hac hca f (p := fun z x => z ∉ E → x = 0) hp)
        refine eventually_congr ?_
        filter_upwards [hVz f,hevent] with z h₁ h₂
        rw [← h₂]
        exact imp_congr_right fun _ => not_iff_not.mp h₁ }
  have hconj (f : Code × (ι → Code) → ℂ) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C) :
      e.U.conjStarAlgEquiv (multiplier q.law f hf hb) =
        (P i).e.U.conjStarAlgEquiv (multiplier (P i).q.law (f ∘ φ) (hf.comp hφ)
          (by obtain ⟨C,hC⟩ := hb; exact ⟨C,fun y => hC (φ y)⟩)) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    change (P i).e.U (V (multiplier q.law f hf hb (V.symm ((P i).e.U.symm x)))) = _
    rw [hV,V.apply_symm_apply]
  have hcut (S : Set (Code × (ι → Code))) (hS : MeasurableSet S) :
      e.U.conjStarAlgEquiv (Planar.Recovery.Plane.Arm.Product.cut q.law S hS) = (P i).op (φ ⁻¹' S) (hφ hS) := hconj _ _ _
  refine ⟨⟨K,E,hE,e,?_,?_,?_,?_⟩⟩
  · intro f hf hb
    rw [hconj]
    exact (P i).multipliers _ _ _
  · intro S hS y
    rw [hcut]
    obtain ⟨y',hy,hs⟩ := (P i).restricts s _ (hφ hS) y
    refine ⟨y',hy,hs.trans ?_⟩
    refine indicator_ae_eq_of_ae_eq_set ?_
    filter_upwards [hr i] with ψ hψ
    change φ ((P i).record.read ψ) ∈ S ↔ K.read ψ ∈ S
    rw [hψ]
    rfl
  · intro k l hkl t ht
    exact (hcut _ (measurable_slotEvent k ht)) ▸ op_remote hopen hne s P K r hr i hkl t ht
  · intro d
    obtain rfl : d = dι := Subsingleton.elim _ _
    exact Frame.omission hopen hne s P K r hc hr

/-- The one-slot records of the many-hole chart commute with every other hole. -/
def Many.drawing {g : ι → Halo} {t : ℝ} (m : Many Ω M D j (fun i => (g i).hole t)) :
    Drawing Ω M j D g t where
  q := m.K.chart m.E m.measurable
  e := m.e
  multipliers := m.multipliers
  remote _ _ hik s hs := m.remote hik s hs

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
