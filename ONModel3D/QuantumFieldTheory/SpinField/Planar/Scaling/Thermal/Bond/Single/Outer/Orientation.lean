module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Pulse.Far

/-! The centered shell limit selects a positive dipole outside the unit box by a translation and a doubling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation (Point)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

variable {r B : ℝ} {v w : Magnetic Q} {F : Test}

variable {Δ d : ℝ} {hQ : HasProducts Q} {X : Pulse} (hs : Scales Q Δ)

include hs in
theorem estimate {Y : ℕ → Pulse} (hn : ‖v‖ = 1)
    (hl : Tendsto (fun m => predict (1/4) ((Y m).value hQ)) atTop (𝓝 v)) :
    Estimate Y hQ := by
  intro δ hδ
  filter_upwards [hl.norm.eventually_lt_const (show ‖v‖ < 1+δ by rw [hn]; linarith only [hδ])]
    with i hi
  exact near hs hi

theorem mixed {Y : ℕ → Pulse} (hv : Germ 1 v) (hn : ‖v‖ = 1)
    (hl : Tendsto (fun m => predict (1/4) ((Y m).value hQ)) atTop (𝓝 v)) :
    Tendsto (fun m => ⟪(Y m).value hQ,v⟫_ℝ) atTop (𝓝 1) := by
  have ht := hl.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v))
  rw [real_inner_self_eq_norm_sq,hn,one_pow] at ht
  exact ht.congr fun _ => inner (germ hv le_rfl)

variable (hd : 0 < d) (hv : Germ 1 v) (hn : ‖v‖ = 1)
    (hl : Tendsto (fun m => predict (1/4) ((X.chain Δ d m).value hQ)) atTop (𝓝 v))
include hs hd hv hn hl

theorem centered (Y : Pulse) : ⟪v,probe Q Y.constant⟫_ℝ = 0 := by
  have hf : Outside (1/4) Y.constant := fun _ _ _ => rfl
  have he := eigen hs (estimate hs hn hl) hv hn (mixed hv hn hl) (mem hf)
  rw [action_probe,show resize Δ ⟨2,zero_lt_two⟩ Y.constant = Y.constant by ext; rfl] at he
  have hb : (1/2:ℝ)^d < 1 :=
    (Real.strictAnti_rpow_of_base_lt_one (by norm_num : (0:ℝ) < 1/2) (by norm_num) hd).trans_eq
      (Real.rpow_zero _)
  exact (mul_eq_zero.mp (show (1-(1/2:ℝ)^d) * ⟪v,probe Q Y.constant⟫_ℝ = 0 by
    rw [sub_mul,one_mul,sub_eq_zero]
    exact he)).resolve_left (sub_pos.mpr hb).ne'

theorem oriented (hi : Invariant Q) (ha : 0 < a) (hx : X.supported a)
    (hp : X.pair.Admissible) (hg : 0 < X.gain) (ht : 0 < ⟪v,motion hi v⟫_ℝ) :
    ∃ H : Infrared.Dipole, H.Admissible ∧ H.Outside ∧ 0 < ⟪v,dipole H hQ⟫_ℝ := by
  have he := estimate hs hn hl
  have hm := mixed hv hn hl
  obtain ⟨m,hm',b,_,hb,hb'⟩ := (((lateral he hv hn hm hi).eventually_const_lt ht).and
    (X.shrinks (Δ := Δ) d hx ha 1 one_pos)).exists
  let Y := X.chain Δ d m
  have hy : Y.pair.Admissible := X.scaled Δ d (Pulse.mesh m) hp
  refine ⟨_,Y.moved Δ hy,Y.outside Δ hb.le hb',?_⟩
  have h₁ : 0 < ⟪v,(Y.far Δ).value hQ⟫_ℝ := by
    rw [Y.far_value hQ Δ hs hi,eigen hs he hv hn hm (pulse_front hi hb.le hb')]
    exact mul_pos (by positivity) hm'
  rw [Pulse.value,real_inner_smul_right,inner_sub_right,centered hs hd hv hn hl,sub_zero] at h₁
  have h₂ : 0 < (Y.far Δ).gain :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (mul_pos
      (Real.rpow_pos_of_pos (Pulse.mesh m).property _) hg)
  exact pos_of_mul_pos_right h₁ h₂.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end
