module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Depth

/-! Read the terminal joint kernel on a real formal arc. The substitution
commutes with complexification at the level of individual entries and
with calibration by the separate two-point reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset Filter PowerSeries WordJet
open UniqueCFT.Rigidity.Arc (complexSeries)
open scoped Topology

variable {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {a : Terminal.Arc ι} {q : Letter.Pattern A → MvPowerSeries ι ℝ} {k : ℕ}

local notation "R" => MvPowerSeries ι ℝ

def extend : Direction →+* PowerSeries ℂ := MvPowerSeries.map (algebraMap ℝ ℂ)

theorem extend_coeff (p : Direction) (k : ℕ) :
    coeff k (extend p) = Complex.ofReal (coeff k p) := rfl

theorem extend_const (x : ℝ) : extend (C x) = C (x:ℂ) :=
  MvPowerSeries.map_C _ _

theorem extend_inv (p : Direction) : extend p⁻¹ = (extend p)⁻¹ := by
  have he : constantCoeff (extend p) = Complex.ofReal (constantCoeff p) := rfl
  by_cases h : constantCoeff p = 0
  · rw [PowerSeries.inv_eq_zero.mpr h,map_zero,PowerSeries.inv_eq_zero.mpr
      (show constantCoeff (extend p) = 0 by rw [he,h,Complex.ofReal_zero])]
  apply (PowerSeries.eq_inv_iff_mul_eq_one (show constantCoeff (extend p) ≠ 0 by
    rw [he]; exact Complex.ofReal_ne_zero.mpr h)).mpr
  rw [← map_mul,PowerSeries.inv_mul_cancel _ h,map_one]

variable {ρ : MvPowerSeries ι ℝ →+* Direction}

def Realizes (ρ : R →+* Direction) (a : Terminal.Arc ι) : Prop :=
  ∀ p, extend (ρ p) = arcMap a p

omit [DecidableEq ι] in
theorem real_arc {v : FormalMultilinearSeries ℝ ℝ (ι → ℝ)}
    (ha : IsLocalHom a) (hr : Residue.Fixed.Represents a v) :
    ∃ ρ, Realizes ρ a := by
  let x (i : ι) := PowerSeries.mk (fun k => v.coeff k i)
  have hx (i : ι) : extend (x i) = a (MvPowerSeries.X i) := by
    apply PowerSeries.ext
    intro n
    rw [extend_coeff,hr]
    exact congrArg Complex.ofReal (coeff_mk n (fun k => v.coeff k i))
  have h₀ (i : ι) : constantCoeff (x i) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero]
    change constantCoeff (extend (x i)) = 0
    rw [hx,Terminal.centered_coordinate a ha]
  have hs := MvPowerSeries.hasSubst_of_constantCoeff_zero h₀
  refine ⟨(MvPowerSeries.substAlgHom hs).toRingHom,fun p => ?_⟩
  change extend (MvPowerSeries.substAlgHom hs p) = a (complexSeries ι p)
  rw [MvPowerSeries.substAlgHom_apply]
  change MvPowerSeries.map (algebraMap ℝ ℂ) (MvPowerSeries.subst x p) =
    a (complexSeries ι p)
  rw [MvPowerSeries.map_subst hs,Terminal.arc_subst a ha]
  change MvPowerSeries.subst (fun i => extend (x i)) (complexSeries ι p) = _
  simp only [hx]

namespace Realizes

omit [DecidableEq ι] in
theorem initial (h : Realizes ρ a) (ha : IsLocalHom a) (p : R) :
    coeff 0 (ρ p) = MvPowerSeries.constantCoeff p := by
  apply Complex.ofReal_injective
  rw [← extend_coeff,h _,arcMap_zero ha]

omit [Fintype ι] [DecidableEq ι] in
theorem scalar (h : Realizes ρ a) {S : Finset Site} (f : (↥S → A) → ℝ) :
    extend (ρ (Profile.scalar q f)) = target a q f := by
  rw [h _,scalar_map]

end Realizes

namespace Panel

variable (T : Panel A)

def response (ρ : R →+* Direction) (q : Letter.Pattern A → R) (f : T.Test) :=
  ρ (Profile.scalar q f)

def conditional (ρ : R →+* Direction) (q : Letter.Pattern A → R) (o : T.Ω) (i : T.I) :=
  (T.response ρ q (T.marginal o i))⁻¹ * T.response ρ q (T.marked o i)

def prediction (ρ : R →+* Direction) (q : Letter.Pattern A → R) :=
  ∑ o ∈ T.atoms, T.response ρ q (T.joint o) * ∏ i ∈ T.legs, T.conditional ρ q o i

def normalized (ρ : R →+* Direction) (q : Letter.Pattern A → R) :=
  T.prediction ρ q * ∏ i ∈ T.legs,
    (C (Real.sqrt (T.mass q (T.pair i))) * ρ (T.root q i))⁻¹

omit [Fintype ι] [DecidableEq ι] in
theorem leg_eq (h : Realizes ρ a) (o : T.Ω) (i : T.I) (hm : 0 < T.mass q (T.marginal o i)) :
    T.value (T.mass q) (target a q) (fun i => arcMap a (T.root q i)) o i =
      extend (T.conditional ρ q o i * (C (Real.sqrt (T.mass q (T.pair i))) * ρ (T.root q i))⁻¹) := by
  let m := T.mass q (T.marginal o i)
  let d := Real.sqrt (T.mass q (T.pair i))
  have he : (C (Complex.ofReal (m⁻¹)))⁻¹ * C (Complex.ofReal ((m*d)⁻¹)) =
      (C (Complex.ofReal d))⁻¹ := by
    rw [C_inv,C_inv,← map_mul,← Complex.ofReal_inv,← Complex.ofReal_mul,
      ← Complex.ofReal_inv,inv_inv,mul_inv_rev,mul_comm d⁻¹,← mul_assoc,mul_inv_cancel₀ hm.ne',one_mul]
  simp only [value,conditional,response,map_mul,extend_inv,extend_const,h _,scalar_map,
    PowerSeries.mul_inv_rev]
  dsimp only [m,d] at he
  rw [← he]
  ac_rfl

omit [Fintype ι] [DecidableEq ι] in
theorem model_eq (h : Realizes ρ a) (hu : T.Positive (T.mass q)) :
    T.model a q = extend (T.normalized ρ q) := by
  rw [model,result,normalized,prediction,sum_mul,map_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [mul_assoc,← prod_mul_distrib,map_mul,map_prod,response,h _,scalar_map]
  exact congrArg (_ * ·) (prod_congr rfl fun i _ => T.leg_eq h o i (hu.margin o i))

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
