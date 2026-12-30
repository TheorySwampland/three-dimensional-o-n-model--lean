module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Field

/-! A constant multiple of the observing mesh keeps the same
critical law and gives a second vanishing dose. This removes
the restriction of the magnetic tests to the unit ball. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Insertion (Base)
open Equator.Rigid (factor)
open Dipole (corr)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {u n : ℕ → ℕ} {hu : ∀ i, 0 < u i} {s : ℕ → ℝ} {k M : ℕ}

open Stress (position)
open Dose.Sphere (unit)
open Reheat (row)

theorem enlarge (b : Base ν S hS p) (hm : b.Mesh Q u hu)
    (h : Tendsto (fun i => (u i:ℝ) / n i) atTop (𝓝 0)) (D : ℝ) :
    ∃ v : ℕ → ℕ, ∃ hv : ∀ i, 0 < v i, b.Mesh Q v hv ∧
      Tendsto (fun i => (v i:ℝ) / n i) atTop (𝓝 0) ∧
      ∃ c a P : ℝ, 0 < c ∧ c * D < 1 ∧
      (∀ i z, position (reciprocal (v i) (hv i)) z =
        c • position (reciprocal (u i) (hu i)) z) ∧
      Tendsto (fun i => (probeUnit ν S p (reciprocal (u i) (hu i))).val /
        (probeUnit ν S p (reciprocal (v i) (hv i))).val) atTop (𝓝 a) ∧
      Tendsto (fun i => Unit.p ν (v i) / Unit.p ν (u i)) atTop (𝓝 P) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (max 0 D)
  have hK' : (0:ℝ) < K := (le_max_left _ _).trans_lt hK
  let v (i : ℕ) := K*u i
  have hv : ∀ i, 0 < v i := fun i => Nat.mul_pos (Nat.cast_pos.mp hK') (hu i)
  have hvs : StrictMono v := fun _ _ hij => Nat.mul_lt_mul_of_pos_left (hm.1 hij)
    (Nat.cast_pos.mp hK')
  have hvu : Tendsto (fun i => (v i:ℝ) / u i) atTop (𝓝 (K:ℝ)) := by
    refine tendsto_const_nhds.congr fun i => ?_
    rw [show v i = K*u i from rfl,Nat.cast_mul,mul_div_cancel_right₀ _
      (Nat.cast_pos.mpr (hu i)).ne']
  obtain ⟨Δ,e,hd,_⟩ := b.recovers.joint b.free b.nonzero hm.1 hm.2
  obtain ⟨hl,hw,hP,_⟩ := b.recovers.moving_units b.free b.nonzero hm.1 hm.2 hd hK' hv hvu
  refine ⟨v,hv,⟨hvs,hl⟩,?_,(K:ℝ)⁻¹,(K:ℝ)^(-Δ),_,by positivity,?_,?_,?_,hP⟩
  · have ht := h.const_mul (K:ℝ)
    rw [mul_zero] at ht
    exact ht.congr fun i => by rw [show v i = K*u i from rfl,Nat.cast_mul,mul_div_assoc]
  · rw [inv_mul_lt_iff₀ hK',mul_one]
    exact (le_max_right _ _).trans_lt hK
  · intro i z
    funext j
    simp only [position,Pi.smul_apply,smul_eq_mul,reciprocal,v,Nat.cast_mul,mul_inv]
    ring
  refine hw.congr fun i => ?_
  rw [Bond.b,Bond.b,dite_eq_left (hv i),dite_eq_left (hu i),div_inv_eq_mul,mul_comm,
    ← div_eq_mul_inv]

variable {X : Config 2 k} {x : ℕ → Fin k → Site} {μ : Crossing.Spectrum} {Δ : ℝ}

theorem ambient_spin (b : Base ν S hS p) (hm : b.Mesh Q u hu) (r : Bond.Radial Q Δ μ)
    (hn : ∀ i, 0 < n i) (h : Tendsto (fun i => (u i:ℝ) / n i) atTop (𝓝 0))
    (hi : Function.Injective X)
    (hx : Tendsto (fun i => position (reciprocal (u i) (hu i)) ∘ x i) atTop (𝓝 X))
    (l : Fin k → Fin 2) :
    Tendsto (fun i => (unit r ν S p (reciprocal (u i) (hu i))).val^k *
      spinMoment (row (Unit.T ν) 1 (n i)) l (x i)) atTop (𝓝 (r.K k l X)) := by
  obtain ⟨v,hv,hv',hvn,c,a,_,hc,hc',he,hw,_⟩ := enlarge b hm h ‖X‖
  obtain ⟨s,hs,hβ⟩ := small_temp b hv hn hvn
  have hy : Tendsto (fun i => position (reciprocal (v i) (hv i)) ∘ x i) atTop (𝓝 (c • X)) :=
    (hx.const_smul c).congr fun i => funext fun j => (he i (x i j)).symm
  have hj : Function.Injective (c • X) := fun _ _ hh =>
    hi (smul_right_injective _ hc.ne' hh)
  have hb (j) : ‖(c • X) j‖ < 1 := by
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hc.le]
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm X j) hc.le).trans_lt hc'
  have ht := interior_spin b hv' r hs hj hb hy l
  have hu' := Dose.Sphere.point r b.free hS b.nonzero (vanishing_reciprocal hm.1 hu) hm.2.1 l hi hx
  have hv'' := Dose.Sphere.point r b.free hS b.nonzero (vanishing_reciprocal hv'.1 hv)
    hv'.2.1 l hj hy
  have hz := ((hw.pow k).mul (ht.sub hv'')).add hu'
  rw [sub_self,mul_zero,zero_add] at hz
  refine hz.congr' ?_
  filter_upwards [hβ] with i hi'
  have hr : row (Unit.T ν) (s i) (v i) = row (Unit.T ν) 1 (n i) := congrArg XY.freeState hi'
  have hp : 0 < (probeUnit ν S p (reciprocal (v i) (hv i))).val := (probeUnit ..).property
  simp only [hr,unit,mul_pow,div_pow]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent
end
