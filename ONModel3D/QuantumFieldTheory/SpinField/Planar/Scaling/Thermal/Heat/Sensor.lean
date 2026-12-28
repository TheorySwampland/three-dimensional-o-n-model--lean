module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.DoseScale

/-! Read a heat bond away from two fixed magnetic legs. The
continuum density is defined by the first lattice direction. A joint
limit for moving positions and nonnegative dose increments identifies
all three directions and gives continuity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sensor

open Critical Collision Filter MeasureTheory Set NonGaussian
open QFTInfra.Foundation (Point)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical.Interaction (radius)
open Reheat (profile)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {t : ℝ} {P Q : FieldLaw 2}

def off (d : Kernel.Position) : Set (Point 2) := {v | v ≠ d.1 ∧ v ≠ d.2}

theorem opened (d : Kernel.Position) : IsOpen (off d) :=
  (isClosed_singleton (x := d.1)).isOpen_compl.inter
    (isClosed_singleton (x := d.2)).isOpen_compl

theorem full (d : Kernel.Position) : ∀ᵐ v ∂volume, v ∈ off d :=
  (volume.ae_ne d.1).and (volume.ae_ne d.2)

def parameter (d : Kernel.Position) := Ici (0:ℝ) ×ˢ off d

def sample (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (d : Kernel.Position)
    (j : Fin 3) (i : ℕ) (x : ℝ × Point 2) : ℝ :=
  let b := reciprocal (u i) (h.pos i)
  outerUnit (probeUnit ν S p) (profile P (radius (d.1 - d.2))) b *
    (ProbabilityTheory.covariance (cosine (outerWord b d))
      (bondValue 2 (Collision.cell b x.2,j)) (Reheat.row (Unit.T ν) (t+x.1) (u i)).toMeasure /
      Unit.p ν (u i))

def density (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (d : Kernel.Position)
    (w : ℝ) (v : Point 2) : ℝ := limUnder atTop fun i => sample h d 0 i (w,v)

def Moving (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (d : Kernel.Position) : Prop :=
  ∀ x ∈ parameter d, ∀ j : Fin 3,
    Tendsto (fun z : ℕ × (ℝ × Point 2) => sample h d j z.1 z.2)
      (atTop ×ˢ 𝓝[parameter d] x) (𝓝 (density h d x.1 x.2))

variable {h : HeatedLimit ν S p (Unit.T ν) t u Q P} {d : Kernel.Position}

private theorem fixed {A : Set (ℝ × Point 2)} {x : ℝ × Point 2}
    (F : ℕ → ℝ × Point 2 → ℝ) (l : ℝ) (hx : x ∈ A)
    (he : Tendsto (fun z : ℕ × (ℝ × Point 2) => F z.1 z.2)
      (atTop ×ˢ 𝓝[A] x) (𝓝 l)) :
    Tendsto (fun i => F i x) atTop (𝓝 l) := by
  have ht : Tendsto (fun i : ℕ => (i,x)) atTop (atTop ×ˢ 𝓝[A] x) :=
    tendsto_id.prodMk (tendsto_const_nhdsWithin hx)
  exact he.comp ht

private theorem continuous (A : Set (ℝ × Point 2)) (F : ℕ → ℝ × Point 2 → ℝ)
    (L : ℝ × Point 2 → ℝ)
    (he : ∀ x ∈ A, Tendsto (fun z : ℕ × (ℝ × Point 2) => F z.1 z.2)
      (atTop ×ˢ 𝓝[A] x) (𝓝 (L x))) :
    ContinuousOn L A := by
  intro x hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨I,hI,V,hV,hIV⟩ := mem_prod_iff.mp
    (Metric.tendsto_nhds.mp (he x hx) _ (half_pos hε))
  filter_upwards [hV,self_mem_nhdsWithin] with y hy hy'
  refine lt_of_le_of_lt (le_of_tendsto ((fixed F (L y) hy' (he y hy')).dist
    (tendsto_const_nhds (x := L x))) ?_) (half_lt_self hε)
  filter_upwards [hI] with i hi
  exact (show dist (F i y) (L x) < ε/2 from
    hIV (show (i,y) ∈ I ×ˢ V from ⟨hi,hy⟩)).le

theorem Moving.fixed (hm : Moving h d) {x : ℝ × Point 2}
    (hx : x ∈ parameter d) (j : Fin 3) :
    Tendsto (fun i => sample h d j i x) atTop (𝓝 (density h d x.1 x.2)) :=
  Sensor.fixed (sample h d j) _ hx (hm x hx j)

theorem Moving.continuous (hm : Moving h d) :
    ContinuousOn (Function.uncurry (density h d)) (parameter d) :=
  Sensor.continuous _ (sample h d 0) (Function.uncurry (density h d)) (fun x hx => hm x hx 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sensor
