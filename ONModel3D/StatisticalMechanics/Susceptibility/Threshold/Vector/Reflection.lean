module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Gram

/-! Covariance of the insertion under the half-turn reversing a
coordinate axis. The vacuum part fixes the scalar subtraction exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector

open QuantumFieldTheory.SpinField Critical Planar.Scaling Planar.Scaling.Thermal
open Critical.Interaction (Kernel)
open Planar.Stress Planar.Stress.Geometry
open Insertion.Radial hiding pole step shrink
open Insertion.Radial.Buffer (step shrink)
open Dose.Leg
open Dose.Leg.Insert (site site_radius action prepare)
open Dose.Neutral.Dipole (vacuum emptyWord)
open QFTInfra.Foundation QFTInfra.CFT

variable {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ : ℝ} {K : Kernel 2}
    (r : Bond.Radial Q Δ μ) (g : Geometry r.K Δ) (hw : NonGaussian.Pairing.WordBound Q)

theorem radius_signed (i : Fin 3) (b : Bool) : radius (signed b (site i)) = 1/2 := by
  cases b <;> simp [signed,radius_neg,site_radius]

private theorem flip_word (g : Geometry K Δ) (i : Fin 3) (a : Word) :
    flip K Δ i (vector (magneticExtension K) Δ a) =
    vector (magneticExtension K) Δ ((a.good.plane (pair_lt i).ne (-Real.pi)).word a.label) := by
  rw [Dose.Leg.flip,vector_eq_state,vector_eq_state,turn_state g.conformal (pair_lt i).ne _ _ a.good]
  rfl

theorem vacuum_fixed (g : Geometry K Δ) (i : Fin 3) :
    flip K Δ i (vacuum K Δ) = vacuum K Δ := by
  have he : half i ∘ emptyWord.point = emptyWord.point := funext fun k => Fin.elim0 k
  rw [vacuum,Dose.Leg.flip,vector_eq_state,turn_state g.conformal (pair_lt i).ne _ _ emptyWord.good]
  exact congrArg (state _ _ _) he

private theorem reverse_step (i j : Fin 3) (hij : i ≠ j) (a : Word) :
    let v := (a.good.plane (pair_lt j).ne (-Real.pi)).word a.label
    half j ∘ (Insertion.Radial.Buffer.step (site_radius i) 0 a).point = (Insertion.Radial.Buffer.step (radius_signed i false) 0 v).point := by
  intro v
  change half j ∘ (Fin.cons (site i) (shrink • a.point) : Config 2 (a.length+1)) =
    Fin.cons (-site i) (shrink • (half j ∘ a.point))
  funext k
  cases k using Fin.cases with
  | zero =>
    rw [Function.comp_apply,Fin.cons_zero,Fin.cons_zero,Insert.half_site,ite_eq_right hij.symm]
  | succ k =>
    rw [Function.comp_apply,Fin.cons_succ,Fin.cons_succ,Pi.smul_apply,Pi.smul_apply,
      Function.comp_apply]
    ext l
    simp only [half_apply,Pi.smul_apply,smul_eq_mul]
    split <;> simp

include g hw

theorem flip_action (i j : Fin 3) (hij : i ≠ j) (x : Magnetic r.K Δ) :
    flip r.K Δ j (action r.K Δ (site_radius i) x) =
      action r.K Δ (radius_signed i false) (flip r.K Δ j x) := by
  have he : (flip r.K Δ j).comp (action r.K Δ (site_radius i)) =
      (action r.K Δ (radius_signed i false)).comp (flip r.K Δ j) := by
    apply clm_ext_vector
    intro a
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,Insert.action_word r g hw,
      map_smul,flip_word g,flip_word g,Insert.action_word r g hw,Insertion.Radial.Buffer.mass,
      Insertion.Radial.Buffer.mass,site_radius,radius_signed,vector_eq_state,vector_eq_state]
    exact congrArg (fun y : Magnetic r.K Δ => ((1/2:ℝ)^Δ * energy Δ a.length shrink) • y)
      (congrArg (state (magneticExtension r.K) Δ (Insertion.Radial.Buffer.step (site_radius i) 0 a).label)
        (reverse_step i j hij a))
  exact DFunLike.congr_fun he x

theorem on_vacuum (i : Fin 3) :
    action r.K Δ (site_radius i) (vacuum r.K Δ) =
      (1/2:ℝ)^Δ • pole r.K Δ (site i) := by
  let a := Insertion.Radial.Buffer.step (site_radius i) 0 emptyWord
  have hl : a.label = fun _ : Fin 1 => (0:Fin 2) := by funext k; fin_cases k; rfl
  have hp : a.point = fun _ : Fin 1 => site i := by funext k; fin_cases k; rfl
  rw [vacuum,Insert.action_word r g hw,Insertion.Radial.Buffer.mass,site_radius,energy,
    show emptyWord.length = 0 from rfl,pow_zero,mul_one,vector_eq_state]
  erw [hl,hp]
  rfl

omit g hw in
theorem unit_factor (Δ d : ℝ) : Insert.unit Δ d = (1/2:ℝ)^Δ * (1/2:ℝ)^d := by
  have hh : 0 < (1/2:ℝ) := by norm_num
  rw [Insert.unit,show shrink = (1/2:ℝ)*(1/2) from by norm_num [shrink],Real.mul_rpow hh.le hh.le]
  simp only [← Real.rpow_add hh]
  congr 1
  ring

theorem corrected (i : Fin 3) (d c : ℝ) (x : Magnetic r.K Δ) :
    ((1/2:ℝ)^Δ)⁻¹ • action r.K Δ (site_radius i) (x - c • vacuum r.K Δ) =
    prepare r.K Δ d i ((1/2:ℝ)^d • x) - c • pole r.K Δ (site i) := by
  have hp (q : ℝ) : 0 < (1/2:ℝ)^q := by positivity
  rw [map_sub,map_smul,on_vacuum r g hw,smul_sub,smul_comm _ c,inv_smul_smul₀ (hp Δ).ne',
    prepare,map_smul,unit_factor,mul_inv,smul_smul,mul_assoc,inv_mul_cancel₀ (hp d).ne',mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector
end
