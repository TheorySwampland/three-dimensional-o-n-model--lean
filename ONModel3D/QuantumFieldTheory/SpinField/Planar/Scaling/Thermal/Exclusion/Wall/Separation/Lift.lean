module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Angular

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Table

/-! Lift a magnetic event to angular events. Two disjoint events can
be lifted disjointly at every lattice point. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {I : Type*} {w : I → Annulus t} {E F : Set (I → ℝ)}
  {A B : ι → Set Spin} {X : ι → Reading} {U : Ultrafilter ι}

structure Lift (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (w : I → Annulus t)
    (E : Set (I → ℝ)) (A : ι → Set Spin) : Prop where
  measurable : MeasurableSet E
  angular : ∀ i, MeasurableSet (A i)
  mixed : ∀ G : Decision I,
    Tendsto (fun i => ∫ σ in A i, (G.pull w).lattice h (j i) σ ∂vacuum) l
      (𝓝 (∫ x in E, G.read x ∂record w Q))

namespace Lift

theorem union (he : Lift h l j w E A) (hf : Lift h l j w F B) (hS : IsRawField S)
    (hd : Disjoint E F) (ha : ∀ i, Disjoint (A i) (B i)) :
    Lift h l j w (E ∪ F) (fun i => A i ∪ B i) := by
  refine ⟨he.measurable.union hf.measurable,fun i => (he.angular i).union (hf.angular i),
    fun G => ?_⟩
  rw [setIntegral_union hd hf.measurable (G.first _).integrableOn (G.first _).integrableOn]
  exact ((he.mixed G).add (hf.mixed G)).congr fun i =>
    (setIntegral_union (ha i) (hf.angular i)
      ((lattice_valid h hS _ _).int vacuum).integrableOn
      ((lattice_valid h hS _ _).int vacuum).integrableOn).symm

theorem pair (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j l atTop)
    (he : MeasurableSet E) (hf : MeasurableSet F) (hd : Disjoint E F) (w : I → Annulus t) :
    ∃ A B, Lift h l j w E A ∧ Lift h l j w F B ∧ ∀ i, Disjoint (A i) (B i) := by
  let b := fun x => if x ∈ E then (1:Fin 3) else if x ∈ F then 2 else 0
  have hb : Measurable b := Measurable.ite he measurable_const
    (Measurable.ite hf measurable_const measurable_const)
  have hs : Supported h l j (fun _ => Set.univ) w :=
    fun k => .of_forall fun i _ _ hh => congrArg (fun σ => Window.normalized h (j i) σ (w k).val)
      (funext fun x => hh x trivial)
  obtain ⟨L,_,ht⟩ := (hs.access hS hb).table hb hν hS hj
  have h₁ : {x | b x = 1} = E := by
    ext x
    by_cases hx : x ∈ E <;> by_cases hy : x ∈ F <;> simp [b,hx,hy]
  have h₂ : {x | b x = 2} = F := by
    ext x
    by_cases hx : x ∈ E
    · simp [b,hx,Set.disjoint_left.mp hd hx]
    by_cases hy : x ∈ F <;> simp [b,hx,hy]
  have hm (k : Fin 3) : Lift h l j w {x | b x = k} (fun i => {σ | L i σ = k}) :=
    ⟨hb (measurableSet_singleton k),fun i => ht.observed i (measurableSet_singleton k),
      ht.mixed k⟩
  refine ⟨_,_,h₁ ▸ hm 1,h₂ ▸ hm 2,fun i => Set.disjoint_left.mpr ?_⟩
  exact fun _ hx hy => (by decide : (1:Fin 3) ≠ 2) (Eq.trans (Eq.symm hx) hy)

theorem marginal (he : Lift h l j w E A) :
    Tendsto (fun i => vacuum.real (A i)) l (𝓝 ((record w Q).real E)) := by
  have hh (i : ℕ) (σ : Spin) : ((Decision.one I).pull w).lattice h i σ = 1 := rfl
  simpa only [hh,Decision.read_one,setIntegral_const,smul_eq_mul,mul_one] using
    he.mixed (Decision.one I)

theorem cost (he : Lift h l j w E A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j l atTop) (G : Decision I) :
    Tendsto (fun i => loss vacuum ((A i).indicator 1) ((G.pull w).lattice h (j i))) l
      (𝓝 (G.cost ((record w Q).restrict Eᶜ) ((record w Q).restrict E))) := by
  rw [Decision.cost,setIntegral_compl he.measurable (G.first _),integral_sub (integrable_const _)
    (G.first _),setIntegral_const,smul_eq_mul,mul_one]
  refine (((record_limit h hν hS hj w G).sub (he.mixed G)).add
    (he.marginal.sub (he.mixed G))).congr fun i => ?_
  exact (Table.exact_loss (he.angular i) (lattice_valid h hS _ _)).symm

end Lift
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
