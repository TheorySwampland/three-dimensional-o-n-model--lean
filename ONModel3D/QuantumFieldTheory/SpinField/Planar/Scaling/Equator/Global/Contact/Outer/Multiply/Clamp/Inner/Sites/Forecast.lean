module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Sites.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Sites.Forecast.Kernel

/-! The probabilities in the nested finite table are the conditional
expectations for the corresponding actual digit observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner.Sites

open Filter MeasureTheory Matrix UniqueCFT.Entropy Loop.Time.Light
open Plane (block)
open Plane.Bridge (Config)
open Entry (Head Rim head rim observe)
open Recovery.Block.Variation (cell cells measurable_cell)
open Redraw (flag)
open scoped MeasureTheory

local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable (ν : ProbabilityMeasure Config) {A C B D : Finset Sweep.Site} (k : ℕ)

private theorem sum_cell_restrict {L : Type} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {q : Config → L} (hq : Measurable q) (s : Set Config) :
    ∑ l, ν.toMeasure.real (cell q l ∩ s) = ν.toMeasure.real s := by
  have h := cells (μ := ν.toMeasure.restrict s) hq (integrable_const (1 : ℝ))
  simpa only [setIntegral_const,smul_eq_mul,mul_one,measureReal_restrict_apply (measurable_cell hq _),
    integral_const,measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter] using h.symm

def fullRecord (A C B D : Finset Sweep.Site) (k : ℕ) (σ : Config) :
    Rim A C k × (Rim C B k × Rim B D k) := (rim A C k σ,outside C B D k σ)

theorem measurable_fullRecord (A C B D : Finset Sweep.Site) (k : ℕ) : Measurable (fullRecord A C B D k) :=
  (Entry.measurable_rim _ _ _).prodMk (measurable_outside _ _ _ _)

theorem fullRecord_comap (hAC : A ⊆ C) (hCB : C ⊆ B) (hBD : B ⊆ D) :
    MeasurableSpace.comap (fullRecord A C B D k) inferInstance = Plane.Bridge.Bits.table (block k (D \ A)) := by
  let e := exteriorCoordinates hAC hCB hBD k
  have he : Measurable e := measurable_of_countable e
  have hes : Measurable e.symm := measurable_of_countable e.symm
  rw [← Entry.rim_comap]
  apply le_antisymm
  · exact (he.comp (comap_measurable (rim A D k))).comap_le
  · have h : e.symm ∘ fullRecord A C B D k = rim A D k := by
      funext σ
      exact exteriorWord_read hAC hCB hBD k σ
    exact h ▸ (hes.comp (comap_measurable (fullRecord A C B D k))).comap_le

private theorem ringColumn_cell (u : Rim A C k) (y : Rim C B k) (z : Rim B D k) :
    ringColumn (table ν A C B D k) u (y,z) =
      ν.toMeasure.real (cell (fullRecord A C B D k) (u,y,z)) := by
  let q := observe (block k A)
  let s := cell (fullRecord A C B D k) (u,y,z)
  change (∑ x, ν.toMeasure.real (cell (head A C k) (x,u) ∩ cell (outside C B D k) (y,z))) = _
  refine (Finset.sum_congr rfl fun x _ => ?_).trans
    (sum_cell_restrict ν (Entry.measurable_observe _) s)
  congr 1
  ext σ
  simp only [cell,Set.mem_ofPred_eq,Set.mem_inter_iff,head,fullRecord,Prod.mk.injEq,s,and_assoc]

theorem massZ_cell (z : Rim B D k) :
    massZ (table ν A C B D k) z = ν.toMeasure.real (cell (rim B D k) z) := by
  let q := fun σ => (head A C k σ,rim C B k σ)
  let s := cell (rim B D k) z
  let F (w : Head A C k × Rim C B k) := ν.toMeasure.real (cell q w ∩ s)
  have hq : Measurable q := (Entry.measurable_head _ _ _).prodMk (Entry.measurable_rim _ _ _)
  rw [massZ]
  refine (show (∑ y, ∑ w, table ν A C B D k w (y,z)) = ∑ y, ∑ w, F (w,y) from ?_).trans ?_
  · refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => ?_
    change ν.toMeasure.real (cell (head A C k) w ∩ cell (outside C B D k) (y,z)) = _
    congr 1
    ext σ
    simp only [cell,Set.mem_ofPred_eq,Set.mem_inter_iff,q,s,outside,Prod.mk.injEq,and_assoc]
  rw [← Fintype.sum_prod_type_right F]
  exact sum_cell_restrict ν hq s

theorem labelGiven_forecast (hAC : A ⊆ C) (hCB : C ⊆ B) (hBD : B ⊆ D)
    {I : Type} [DecidableEq I] (a : Head A C k → I) (i : I) :
    ν.toMeasure[(fun σ => flag i (a (head A C k σ))) | Plane.Bridge.Bits.table (block k (D \ A))] =ᵐ[ν.toMeasure]
      fun σ => labelGiven (table ν A C B D k) a (rim A C k σ) (outside C B D k σ) i := by
  let q := fun σ => (observe (block k A) σ,fullRecord A C B D k σ)
  let f (w : Pattern (block k A) × (Rim A C k × (Rim C B k × Rim B D k))) := flag i (a (w.1,w.2.1))
  have hq : Measurable q := (Entry.measurable_observe _).prodMk (measurable_fullRecord _ _ _ _ _)
  rw [← fullRecord_comap k hAC hCB hBD]
  filter_upwards [Reset.kernel_forecast ν.toMeasure hq f] with σ hσ
  refine hσ.trans ?_
  let u := rim A C k σ
  let y := rim C B k σ
  let z := rim B D k σ
  let p := table ν A C B D k
  have hk (x : Pattern (block k A)) : Clamp.kernel ν.toMeasure q (u,y,z) x =
      p (x,u) (y,z) / ringColumn p u (y,z) := by
    rw [Clamp.kernel,ringColumn_cell ν k]
    congr 1
    congr 1
    ext ω
    simp only [q,fullRecord,head,cell,Set.mem_ofPred_eq,
      Set.mem_inter_iff,Prod.mk.injEq,and_assoc,outside]
  change (∑ x, Clamp.kernel ν.toMeasure q (u,y,z) x * flag i (a (x,u))) = labelGiven p a u (y,z) i
  simp only [hk,labelGiven,labelColumn,Label.mass_tag,Matrix.col_apply,Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : a (x,u) = i <;> simp [flag,hx]

theorem record_forecast (f : Rim A C k → Rim C B k → Rim B D k → ℝ) :
    ν.toMeasure[(fun σ => f (rim A C k σ) (rim C B k σ) (rim B D k σ)) |
      Plane.Bridge.Bits.table (block k (D \ B))] =ᵐ[ν.toMeasure]
      fun σ => ∑ u, ∑ y, (ringColumn (table ν A C B D k) u (y,rim B D k σ) /
        massZ (table ν A C B D k) (rim B D k σ)) * f u y (rim B D k σ) := by
  let q := fun σ => ((rim A C k σ,rim C B k σ),rim B D k σ)
  let F (w : (Rim A C k × Rim C B k) × Rim B D k) := f w.1.1 w.1.2 w.2
  have hq : Measurable q := ((Entry.measurable_rim _ _ _).prodMk (Entry.measurable_rim _ _ _)).prodMk
    (Entry.measurable_rim _ _ _)
  rw [← Entry.rim_comap]
  filter_upwards [Reset.kernel_forecast ν.toMeasure hq F] with σ hσ
  refine hσ.trans ?_
  let z := rim B D k σ
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => ?_
  change (ν.toMeasure.real (cell q ((u,y),z)) / ν.toMeasure.real (cell (rim B D k) z)) * f u y z = _
  rw [massZ_cell ν k,ringColumn_cell ν k]
  congr 3
  ext ω
  simp only [q,fullRecord,cell,Set.mem_ofPred_eq,Prod.mk.injEq,outside,and_assoc,z]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner.Sites
end
