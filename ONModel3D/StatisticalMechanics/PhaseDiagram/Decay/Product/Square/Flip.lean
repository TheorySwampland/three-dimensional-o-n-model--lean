module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Double
public import Mathlib.MeasureTheory.Measure.Count

/-! A fair sign that exchanges the two copies at one site, as in
non-gaussianity/reconnect/product.md, section on finite graphs. The two
readings of an exchanged pair are a mean plus or minus the sign times half
the difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square

open MeasureTheory

/-- The uniform law on two signs. -/
def fair : Measure ℤˣ := (2 : ENNReal)⁻¹ • Measure.count

instance : DiscreteMeasurableSpace ℤˣ where
  forall_measurableSet s := ⟨Units.val '' s,.of_discrete,Set.preimage_image_eq _ Units.val_injective⟩

instance : IsProbabilityMeasure fair where
  measure_univ := by
    rw [fair,smul_apply,smul_eq_mul,Measure.count_univ,ENat.card_eq_coe_fintype_card,
      Fintype.card_units_int]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

instance : fair.IsHaarMeasure :=
  have : (Measure.count : Measure ℤˣ).IsHaarMeasure :=
    { lt_top_of_isCompact := fun {K} _ => Measure.count_apply_lt_top.mpr K.toFinite
      open_pos := fun _ _ hu => Measure.count_ne_zero hu }
  Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
    (ENNReal.inv_ne_top.mpr two_ne_zero)

/-- The real value of a sign. -/
def unit (e : ℤˣ) : ℝ := ((e : ℤ) : ℝ)

theorem continuous_unit : Continuous unit := continuous_of_discreteTopology

@[simp] theorem unit_mul (e f : ℤˣ) : unit (e*f) = unit e * unit f := by simp [unit]

@[simp] theorem unit_mul_self (e : ℤˣ) : unit e * unit e = 1 := by
  rw [← unit_mul,Int.units_mul_self]
  simp [unit]

variable {A : Type*}

/-- Exchange the two copies for the negative sign. -/
def flip (e : ℤˣ) (p : A × A) : A × A := if e = 1 then p else p.swap

theorem flip_flip (e f : ℤˣ) (p : A × A) : flip e (flip f p) = flip (e*f) p := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or f with rfl | rfl <;>
    simp [flip]

theorem flip_first (e : ℤˣ) (p : A × A) (f : A → ℝ) :
    f (flip e p).1 = (f p.1 + f p.2)/2 + unit e * ((f p.1 - f p.2)/2) := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp [flip,unit] <;> ring

theorem flip_second (e : ℤˣ) (p : A × A) (f : A → ℝ) :
    f (flip e p).2 = (f p.1 + f p.2)/2 - unit e * ((f p.1 - f p.2)/2) := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp [flip,unit] <;> ring

theorem continuous_flip [TopologicalSpace A] :
    Continuous fun q : ℤˣ × (A × A) => flip q.1 q.2 := by
  refine continuous_prod_of_discrete_left.mpr fun e => ?_
  change Continuous (flip e)
  unfold flip
  by_cases h : e = 1
  · simp only [h,ite_true]
    exact continuous_id
  · simp only [h,ite_false]
    exact continuous_swap

variable {B C E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  [MeasurableSpace E] {μ : Measure A} {ν : Measure B} {ρ : Measure C} {τ : Measure E}

theorem flip_preserving [SFinite μ] (e : ℤˣ) :
    MeasurePreserving (flip e) (μ.prod μ) (μ.prod μ) := by
  unfold flip
  by_cases h : e = 1
  · simp only [h,ite_true]
    exact .id _
  · simp only [h,ite_false]
    exact Measure.measurePreserving_swap

/-- Regroup two pairs by their entries. -/
def shuffle (p : (A × B) × (C × E)) : (A × C) × (B × E) := ((p.1.1,p.2.1),(p.1.2,p.2.2))

theorem shuffle_preserving [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite τ] :
    MeasurePreserving (shuffle (A := A) (B := B) (C := C) (E := E))
      ((μ.prod ν).prod (ρ.prod τ)) ((μ.prod ρ).prod (ν.prod τ)) := by
  have h1 := measurePreserving_prodAssoc μ ν (ρ.prod τ)
  have h2 := (measurePreserving_prodAssoc ν ρ τ).symm
  have h3 := (Measure.measurePreserving_swap (μ := ν) (ν := ρ)).prod (.id τ)
  have h4 := measurePreserving_prodAssoc ρ ν τ
  have h5 := (measurePreserving_prodAssoc μ ρ (ν.prod τ)).symm
  exact h5.comp (((MeasurePreserving.id μ).prod (h4.comp (h3.comp h2))).comp h1)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square
end
