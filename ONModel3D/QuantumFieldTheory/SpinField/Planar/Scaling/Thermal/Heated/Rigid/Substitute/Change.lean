module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute.Placement

/-! The normalized mirror of a scalar residual at a moving positive
width is unchanged by a vanishing dose. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed
open Dose
open Dose.Scalar (Test meter remove reference)
open Heated.Insertion (Base)
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {F : Observable} {r n j k : ℕ} {A C ε : ℝ}

open Stress.Fixed.Shell (mirror)
open Heated.Insertion (centered centered_continuous centered_depends)
open Truncate (Strong high high_pow high_nonneg)
open Detect (Row)

variable {G : Observable} {R s : ℕ} {β a B : ℝ}

open QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Heat (cosine)
open Heated.Exterior (gridWord)
open Heated.Insertion (mark far)
open Tangent (edgePair bondWord)

open Horizon (Scale image)
open QFTInfra.CFT
open Critical.Interaction hiding radius

variable {Q : FieldLaw 2} {m : Scale ν S hS p Q}
    {k H : ℕ → ℕ} {h t : ℝ}


def coefficient (m : Scale ν S hS p Q) (k : ℕ) (i : ℕ) :=
  (Unit.p ν (pitch k) * gain ν S p k) / (Unit.p ν (m.u i) * weight m i ^ 2)

theorem weight_pos (m : Scale ν S hS p Q) (i : ℕ) : 0 < weight m i := (probeUnit ..).property

theorem coefficient_limit {Δ e : ℝ} (hd : Bond.Detected Q Δ e) (ht : 0 < t)
    (hk : Tendsto (fun i => (pitch (k i):ℝ)/m.u i) atTop (𝓝 t)) :
    Tendsto (fun i => coefficient m (k i) i) atTop (𝓝 (t^(2*Δ-e))) := by
  obtain ⟨_,hw,hp,_⟩ := m.base.recovers.moving_units m.base.free m.base.nonzero m.mesh.1
    m.mesh.2 hd ht (fun i => pitch_pos (k i)) hk
  have hh := hp.div (hw.pow 2) (by positivity)
  rw [← Real.rpow_mul_natCast ht.le,← Real.rpow_sub ht,show -e - -Δ * (↑(2:ℕ)) = 2*Δ-e by
    push_cast; ring] at hh
  refine hh.congr fun i => ?_
  change (Unit.p ν (pitch (k i)) / Unit.p ν (m.u i)) /
    (Bond.b ν S p (pitch (k i)) / Bond.b ν S p (m.u i))^2 = _
  rw [Bond.b,Bond.b,dite_eq_left (pitch_pos _),dite_eq_left (m.pos _)]
  have h₁ := Unit.p_pos m.base.free (m.u i)
  have h₂ := weight_pos m i
  have h₃ := (probeUnit ν S p (reciprocal (pitch (k i)) (pitch_pos _))).property
  unfold coefficient gain weight
  unfold weight at h₂
  field_simp

private theorem at_mark {x : ℕ → Fin (1+1) → Site} {X : Config 2 (1+1)}
    (hi : Function.Injective X) (hz : ∀ j, X j 0 ≠ 0)
    (hx : Tendsto (fun i => m.atSite i ∘ x i) atTop (𝓝 X))
    (hH : Tendsto (fun i => (H i:ℝ)/m.u i) atTop (𝓝 h)) (l : Fin 2) :
    Tendsto (fun i => (Unit.p ν (m.u i))⁻¹ * (weight m i ^ 2 *
      (bondWord (m.law i) (fun _ => edges (H i) l) (x i) -
        bondWord ν (fun _ => edges (H i) l) (x i)))) atTop (𝓝 0) := by
  have hsep : Function.Injective (Fin.append (fun _ : Fin 1 => markSite h l) X) := by
    refine Fin.append_injective_iff.mpr ⟨Function.injective_of_subsingleton _,hi,?_⟩
    intro _ j he
    exact hz j ((congrFun he.symm 0).trans (marker_zero h l))
  have hm : Heated.Exterior.marks m.u m.pos (fun i (_ : Fin 1) => edges (H i) l)
      (fun _ => markSite h l) (fun _ => 0) :=
    ⟨fun _ _ => rfl,tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mp (edges_limit hH) l⟩
  exact Tangent.ambient_mark m.base m.mesh m.heat m.small hsep hm hx

set_option maxHeartbeats 600000 in
theorem change {c : ℕ → ℝ} (ht : 0 < t) (hh : 0 < h)
    (hk : Tendsto (fun i => (pitch (k i):ℝ)/m.u i) atTop (𝓝 t))
    (hH : Tendsto (fun i => (H i:ℝ)/m.u i) atTop (𝓝 h)) (hc : Tendsto c atTop (𝓝 a)) :
    Tendsto (fun i => (Unit.p ν (m.u i))⁻¹^2 *
      (product (m.law i) (remove (m.law i) (c i) (test ν S p (m.law i) (k i))) (H i) -
        product ν (remove ν (c i) (test ν S p ν (k i))) (H i))) atTop (𝓝 0) := by
  obtain ⟨_,_,hd,_⟩ := m.base.recovers.joint m.base.free m.base.nonzero m.mesh.1 m.mesh.2
  have hs := separated ht hh
  have hr := coefficient_limit hd ht hk
  have hb := covariance_change hs (pegs_limit hk) (opposite_limit hk hH)
  have hz (j) : poles t j 0 ≠ 0 := by rcases pole_zero t j with hj|hj <;> rw [hj] <;> linarith
  have h₁ := at_mark (Fin.append_injective_iff.mp hs).1 hz (pegs_limit hk) hH 1
  have h₂ := at_mark (Fin.append_injective_iff.mp hs).2.1
    (fun j => by simpa [image] using hz j) (opposite_limit hk hH) hH 0
  have h₃ := Tangent.ambient_bonds m.base m.mesh m.heat m.small
    (w := fun i => edges (H i)) (mark_injective hh) (edges_limit hH)
  have hu := (((hr.pow 2).mul hb).sub ((hr.mul hc).mul (h₂.add h₁))).add ((hc.pow 2).mul h₃)
  simp only [add_zero,mul_zero,sub_zero] at hu
  refine hu.congr' ?_
  filter_upwards [m.rows] with i hi
  rw [gram hi,gram (Heated.Insertion.Axis.critical_row m.base.free)]
  have hp := Unit.p_pos m.base.free (m.u i)
  have hw := weight_pos m i
  dsimp only [coefficient,Horizon.Scale.law]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute
end
