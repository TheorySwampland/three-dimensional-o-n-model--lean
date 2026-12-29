module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster

/-! A pulse recorded inside the small ball and its exterior prediction
have the same pairing after conditioning on any intervening open
annulus. As the annulus closes up, the prediction bound gives strong
approximation from inside the sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall

open Critical Critical.Interaction MeasureTheory Filter
open QFTInfra.Foundation (Point)
open NonGaussian (betaChi)
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Layer.Match.Sphere (Row)
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ b r : ℝ}

open Planar.Recovery.Separation (Conditional of_closed)

def core : Set (Point 2) := {x | radius x ≤ 1/8}

def band (r : ℝ) : Set (Point 2) := {x | r < radius x ∧ radius x < 1/4}

theorem split (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (h : Realizes ν S f u Q) (hr : 1/8 < r) (hr' : r < 1/4) :
    Conditional Q core exterior (band r) := by
  let A := {x : Point 2 | radius x ≤ r}
  let B := {x : Point 2 | 1/4 ≤ radius x}
  have hd : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb => hr'.not_ge (hb.trans ha)
  have he : (band r)ᶜ = A ∪ B := by
    ext x
    simp only [band,A,B,Set.mem_compl_iff,Set.mem_union,Set.mem_ofPred_eq,not_and_or,not_lt]
  refine of_closed hν hS (vanishing_reciprocal h.strict h.pos) h.limit.1
    (cluster_competes hν hS hf h.cluster).1 (isClosed_le Collision.radius_continuous continuous_const)
    (isClosed_le continuous_const Collision.radius_continuous) hd he ?_ ?_
  · exact fun _ hx => le_trans hx hr.le
  exact fun _ hx => le_of_lt hx

variable {X : Magnetic Q}

theorem interior_prediction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q)
    (hx : AEStronglyMeasurable[info core] X Q.toMeasure)
    (hv : Germ 1 (Outer.predict (1/4) X))
    (he : ∀ B, ‖Outer.predict (1/4) X‖ < B →
      ∃ r : ℝ, 1/8 < r ∧ r < 1/4 ∧ Tested X r B) :
    AEStronglyMeasurable[info interior] (Outer.predict (1/4) X) Q.toMeasure := by
  let v := Outer.predict (1/4) X
  have ho : AEStronglyMeasurable[info exterior] v Q.toMeasure :=
    (mem_lpMeas_iff_aestronglyMeasurable.mp (Collar.mem.mpr hv)).mono
      (info_mono (fun _ hx => hx.1 : shell 1 ⊆ exterior))
  let U := lpMeas ℝ ℝ (info interior) 2 Q.toMeasure
  have hc : IsClosed (U : Set (Magnetic Q)) :=
    isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := Q.toMeasure) (info_le _)
  suffices hm : v ∈ U from mem_lpMeas_iff_aestronglyMeasurable.mp hm
  change v ∈ (U : Set (Magnetic Q))
  rw [← hc.closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  let B := Real.sqrt (‖v‖^2 + ε^2/2)
  have hB : ‖v‖ < B := Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (by positivity))
  obtain ⟨r,hr,hr',ht⟩ := he B hB
  let z := restrict (band r) X
  have hsub : band r ⊆ interior := fun _ hy =>
    ⟨lt_trans (by norm_num : (0:ℝ) < 1/8) (hr.trans hy.1),hy.2⟩
  have hz : z ∈ U := mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((restrict_measurable (band r) X).mono (info_mono hsub))
  have hb : ‖z‖ ≤ B := restrict_le (fun _ hy => hy.1) ht ((norm_nonneg _).trans hB.le)
  have hp : ⟪z,v⟫_ℝ = ‖v‖^2 :=
    ((split hν hS hf h hr hr').pairing hx ho).trans
      ((Outer.inner (v := X) (Outer.predict_mem (1/4) X)).symm.trans
        (real_inner_self_eq_norm_sq _))
  refine ⟨z,hz,?_⟩
  rw [dist_comm,dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [show B^2 = ‖v‖^2 + ε^2/2 from Real.sq_sqrt (by positivity)] at hsq
  rw [norm_sub_sq_real,hp]
  linarith only [hsq,sq_pos_of_pos hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall
end
