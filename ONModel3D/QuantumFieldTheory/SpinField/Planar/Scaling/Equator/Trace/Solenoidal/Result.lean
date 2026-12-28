module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Solenoidal.Rays
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Contact

/-! Two compact, exactly divergence-free tests suffice at each mesh.
The only remaining scalar reading is the weighted transverse ray
moment, including the original magnetic contact and sensor cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Solenoidal

open Difference Critical Filter
open Collision (State)
open Source (balance Encloses)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology

theorem balance_support (ν : State) (S : LatticeFamily) (z : Spacing → Spacing)
    (a : Spacing) (w : Word) (T : Sensor) (c : ℝ) (i : Fin 3)
    (x : Site) (hx : x ∉ thicken T.sites) :
    balance ν S z a w T c i x = 0 := by
  have hx' : x ∉ T.sites := fun h => hx (subset_thicken T.sites h)
  have hp (b : Fin 3) : x + step b ∉ T.sites := fun h =>
    hx (by simpa using minus_mem T.sites b h)
  have hm (b : Fin 3) : x - step b ∉ T.sites := fun h =>
    hx (by simpa using plus_mem T.sites b h)
  simp [balance, flux, divergence, Source.force, Source.trim, delta, restrict, hp, hm, hx']

def radius (D : Finset Site) := D.sup fun x => (x 1).natAbs

theorem wide_radius (D : Finset Site) : Wide (radius D) D := by
  intro x hx
  have h : (x 1).natAbs ≤ radius D := Finset.le_sup (f := fun y : Site => (y 1).natAbs) hx
  omega

theorem strip_eq (ν : State) {S : LatticeFamily} (hS : IsRawField S)
    (z : Spacing → Spacing) (a : Spacing) (w : Word) (T : Stencil)
    (c : ℝ) (L : ℕ) (D : Finset Site) :
    stripMoment L a w.move D (balance ν S z a w T.toSensor c) =
      ∑ x ∈ rays L D, w.move.weight (latticePoint a.val x) * edge L x *
        (T.reading ν S z a w (L + 1) x + T.contact ν S z a w c (L + 1) x) := by
  simp only [stripMoment, T.balance_eq ν z a w c (L + 1) _ hS]

variable {ν : State} (e : Experiment ν) (S : LatticeFamily) (p : RealTest)
    (w : Word) (s j : ℕ)

def region := thicken (e.sensor s j).sites

def slideWork :=
  let D := region e s j
  pair D (e.vector S p w s j) (shear (mesh j) w.move D) / (2 * (mesh j).val) ^ 2

def stretchWork :=
  let D := region e s j
  pair D (e.vector S p w s j) (axial (radius D) (mesh j) w.move D) / (2 * (mesh j).val)

def reading :=
  let D := region e s j
  stripMoment (radius D) (mesh j) w.move D (e.vector S p w s j)

variable {S}

theorem slide_eq (hS : IsRawField S) (ht : Encloses (mesh j) w (e.sensor s j)) :
    e.shear S p w s j = slideWork e S p w s j := by
  have ha := mul_ne_zero two_ne_zero (mesh j).property.ne'
  simp only [slideWork, region, Experiment.vector, shear_work,
    Source.shear ν (probeUnit ν S p) (mesh j) w (e.sensor s j) (e.contact s j) hS ht,
    Sensor.drift_eq, ← mul_assoc, ← sq, mul_div_cancel_left₀ _ (pow_ne_zero 2 ha)]
  rfl

theorem stretch_eq (hS : IsRawField S) (ht : Encloses (mesh j) w (e.sensor s j)) :
    e.axial S p w s j = stretchWork e S p w s j + reading e S p w s j := by
  have ha := mul_ne_zero two_ne_zero (mesh j).property.ne'
  have he := axial_work _ (mesh j) w.move _ (e.vector S p w s j) (wide_radius (region e s j))
  rw [region, Experiment.vector, traceSum_eq _ _ _ _ _ (balance_support ν S _ _ _ _ _ 1),
    Source.axial ν (probeUnit ν S p) (mesh j) w (e.sensor s j) (e.contact s j) hS ht] at he
  apply mul_left_cancel₀ ha
  simp only [stretchWork, reading, mul_add, mul_div_cancel₀ _ ha]
  exact he

variable {e p w}

theorem checks (hS : IsRawField S)
    (hi : ∀ᶠ s in atTop, ∀ᶠ j in atTop, Encloses (mesh j) w (e.sensor s j))
    (hs : Tendsto (Function.uncurry (slideWork e S p w)) (atTop.curry atTop) (𝓝 0))
    (ha : Tendsto (Function.uncurry (stretchWork e S p w)) (atTop.curry atTop) (𝓝 0))
    (hr : Mirror.Reads e.mirror (reading e S p w)) : e.Checks S p w := by
  have hi' : ∀ᶠ z : ℕ × ℕ in atTop.curry atTop,
      Encloses (mesh z.2) w (e.sensor z.1 z.2) := eventually_curry_iff.mpr hi
  constructor
  · exact hs.congr' (hi'.mono fun z hx => (slide_eq e p w z.1 z.2 hS hx).symm)
  · apply hr.change
    refine (show Tendsto _ _ (𝓝 (0 : ℝ)) from (abs_zero (α := ℝ)) ▸ ha.abs).congr' ?_
    filter_upwards [hi'] with z hz
    rw [stretch_eq _ _ _ _ _ hS hz, add_sub_cancel_right]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Solenoidal
end
