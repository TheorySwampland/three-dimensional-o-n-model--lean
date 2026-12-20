module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Tile.Coordinates
public import Mathlib.Probability.ProductMeasure

/-! Rearrange the two independent product priors as independent
layers of paired spins. The finite curry identity is the finite
specialization of Measure.infinitePi_map_curry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Tile

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Layer
open scoped ENNReal Topology InnerProductSpace

variable {N : ℕ+}

variable {k d Q : ℕ}

abbrev Copies (N : ℕ+) (k : ℕ) :=
  PeriodicConfig N (DyadicTorus k) × PeriodicConfig N (DyadicTorus k)

abbrev Stack (N : ℕ+) (k : ℕ) := Height k → State N k

def prior (N : ℕ+) (k : ℕ) : Measure (State N k) :=
  Measure.pi fun _ : Plane k => (sphereLaw N).prod (sphereLaw N)

instance (N : ℕ+) (k : ℕ) : IsProbabilityMeasure (prior N k) := by
  unfold prior
  infer_instance

abbrev doublePrior (N : ℕ+) (k : ℕ) : Measure (Copies N k) :=
  (spinProduct N (DyadicTorus k)).prod (spinProduct N (DyadicTorus k))

def stack (N : ℕ+) (k : ℕ) : Copies N k ≃ᵐ Stack N k :=
  ((MeasurableEquiv.arrowProdEquivProdArrow (Spin N) (Spin N) (DyadicTorus k)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => Spin N × Spin N) (coord k).symm)).trans
    (MeasurableEquiv.curry (Height k) (Plane k) (Spin N × Spin N))

theorem stack_apply (p : Copies N k) (z : Height k) (u : Plane k) :
    stack N k p z u = (p.1 (point z u),p.2 (point z u)) := by
  let pair := fun t => (p.1 t,p.2 t)
  have he := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ => Spin N × Spin N) (coord k).symm pair (coord k (z,u))
  rw [Equiv.symm_apply_apply] at he
  exact he

theorem stack_preserving (N : ℕ+) (k : ℕ) : MeasurePreserving (stack N k)
    (doublePrior N k) (Measure.pi fun _ : Height k => prior N k) := by
  let μ := (sphereLaw N).prod (sphereLaw N)
  have hp := measurePreserving_arrowProdEquivProdArrow (Spin N) (Spin N) (DyadicTorus k)
    (fun _ => sphereLaw N) (fun _ => sphereLaw N)
  have he := measurePreserving_piCongrLeft (fun _ => μ) (coord k).symm
  have hc : MeasurePreserving (MeasurableEquiv.curry (Height k) (Plane k) (Spin N × Spin N))
      (Measure.pi fun _ => μ) (Measure.pi fun _ : Height k => prior N k) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).measurable,?_⟩
    have hm := Measure.infinitePi_map_curry (fun (_ : Height k) (_ : Plane k) => μ)
    simp only [Measure.infinitePi_eq_pi] at hm
    exact hm
  exact hc.comp (he.comp hp.symm)

def extend (p : Copies N k) : Pair N :=
  (extendPeriod (dyadicProjection k) p.1,extendPeriod (dyadicProjection k) p.2)

theorem continuous_extend (N : ℕ+) (k : ℕ) : Continuous (extend (N := N) (k := k)) :=
  ((continuous_extendPeriod N _).comp continuous_fst).prodMk
    ((continuous_extendPeriod N _).comp continuous_snd)

theorem read_stack (h : 2^(k+2) = d*Q) (p : Copies N k) (z : Height k) (j : Fin (d*d)) :
    read Q (origin k Q d z j) (extend p) = blocks h (stack N k p z) j := by
  funext x
  simp only [Layer.read,extend,extendPeriod,blocks,stack_apply,projection_read h]

theorem read_stack_next (h : 2^(k+2) = d*Q) (p : Copies N k) (z : Height k) (j : Fin (d*d)) :
    read Q (origin k Q d z j + step) (extend p) = blocks h (stack N k p (z+1)) j := by
  funext x
  simp only [Layer.read,extend,extendPeriod,blocks,stack_apply,projection_next h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Tile
end
