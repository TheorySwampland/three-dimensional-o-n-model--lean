module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.PairInsertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Averaging
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! The unnormalized, centered heat response. Every separated
one-bond correlation is nonnegative. For a dipole its total mass is
bounded by a constant times the original two-point expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Insertion

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Reheat (profile)
open Stress (position)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {t Δ e : ℝ} {P Q : FieldLaw 2} {h : HeatedLimit ν S p (Unit.T ν) t u Q P}
    {E : SingleBond} {d : Kernel.Position}

theorem nonneg (he : Insertion h E) (hT : Tendsto (Unit.T ν) atTop atTop)
    (ht : 0 ≤ t) {n : ℕ} (s : Fin n → Bool) {y : Config 2 n} {v : Point 2}
    (hy : Function.Injective y) (hv : ∀ i, v ≠ y i) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ E n s y v w := by
  let a (i : ℕ) := reciprocal (u i) (h.pos i)
  let x (i : ℕ) := Collision.cell (a i) ∘ y
  let z (i : ℕ) := Collision.cell (a i) v
  have ha := Ratio.tendsto_atBot_of_vanishing (vanishing_reciprocal h.strict h.pos)
  have hx : Tendsto (fun i => position (a i) ∘ x i) atTop (𝓝 y) :=
    tendsto_pi_nhds.mpr fun i => (tendsto_rounded (y i)).comp ha
  have hz : Tendsto (fun i => position (a i) (z i)) atTop (𝓝 v) :=
    (tendsto_rounded v).comp ha
  refine ge_of_tendsto (he n s y v hy hv w hw id x z (fun _ => w) tendsto_id hx hz
    (tendsto_const_nhdsWithin (show w ∈ Set.Ici 0 from hw)) 0) ?_
  filter_upwards [Reheat.eventually_band hT (add_nonneg ht hw) h.strict.tendsto_atTop] with i hi
  have hb := (Length.in_band hi).1.le
  have hg := NonGaussian.Bridge.Arm.freeState_ginibre hb
    (NonGaussian.Dipole.local_charge (Sign.charge s (x i)))
    (NonGaussian.Dipole.local_charge (Layer.edge (z i,0)))
  have hm : 0 ≤ mark (Quadrature.row ν (t+w) (u i)) (Sign.charge s (x i))
      (Layer.edge (z i,0)) := by
    unfold mark Quadrature.row
    linarith only [hg]
  rw [Quadrature.row,mark_eq_covariance,Layer.edge,cosine_bond] at hm
  exact mul_nonneg (mul_nonneg
    (pow_nonneg (probeUnit ν S p (a i)).property.le _)
    (inv_nonneg.mpr (Unit.p_nonneg ν _))) hm

def pair (E : SingleBond) (d : Kernel.Position) (z : Point 2) : ℝ :=
  E 2 (Sign.neutral 1) ![d.1,d.2] z 0

theorem density_eq (he : Insertion h E) (hd : d.1 ≠ d.2)
    {z : Point 2} (hz : z ∈ Sensor.off d) :
    Sensor.density h d 0 z = pair E d z / profile P (Critical.Interaction.radius (d.1 - d.2)) := by
  have hx : ((0:ℝ),z) ∈ Sensor.parameter d := ⟨le_rfl,hz⟩
  have ht : Tendsto (fun n : ℕ => (n,((0:ℝ),z))) atTop
      (atTop ×ˢ 𝓝[Sensor.parameter d] ((0:ℝ),z)) :=
    tendsto_id.prodMk (tendsto_const_nhdsWithin hx)
  exact ((he.pair_limit hd hx 0).comp ht).limUnder_eq

theorem recover (he : Insertion h E) (hg : Relative (profile P))
    (hd : d.1 ≠ d.2) {z : Point 2} (hz : z ∈ Sensor.off d) :
    pair E d z = profile P (Critical.Interaction.radius (d.1-d.2)) * Sensor.density h d 0 z := by
  rw [he.density_eq hd hz,mul_div_cancel₀ _ (hg.positive _ (radius_pos (sub_ne_zero.mpr hd))).ne']

theorem total (he : Insertion h E) (hf : Consistent ν S p Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hr : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e) (ht : 0 < t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) :
    ∃ C > (0:ℝ), ∀ d : Kernel.Position, d.1 ≠ d.2 →
      Integrable (pair E d) ∧ (∫ z, pair E d z) ≤ profile P (Critical.Interaction.radius (d.1-d.2)) * C := by
  obtain ⟨C,hC,hb⟩ := Sensor.total hf hν hS hp hT hr hd ht hz h hg
  refine ⟨C,hC,fun d hsep => ?_⟩
  obtain ⟨hi,hi'⟩ := hb d hsep (he.sensor hsep)
  have ha : pair E d =ᵐ[volume] fun z => profile P (Critical.Interaction.radius (d.1-d.2)) *
      Sensor.density h d 0 z := (Sensor.full d).mono fun _ h' => he.recover hg hsep h'
  refine ⟨(hi.const_mul _).congr ha.symm,?_⟩
  rw [integral_congr_ae ha,integral_const_mul]
  exact mul_le_mul_of_nonneg_left hi' (hg.positive _ (radius_pos (sub_ne_zero.mpr hsep))).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Insertion
