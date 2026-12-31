module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Square

/-! All depths use the same list of physical legs, but each panel
may have its own presentation of the list. An arbitrary positive formal
scale cancels from the joint word and the two-point references. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset Filter PowerSeries WordJet
open UniqueCFT.Rigidity.Arc (complexSeries)
open scoped Topology

variable {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {a : Terminal.Arc ι} {q : Letter.Pattern A → MvPowerSeries ι ℝ} {k : ℕ}

local notation "R" => MvPowerSeries ι ℝ

variable {ρ : MvPowerSeries ι ℝ →+* Direction}

omit [Fintype ι] [DecidableEq ι] in
theorem Realizes.constant (h : Realizes ρ a) (x : ℝ) : ρ (algebraMap ℝ R x) = C x := by
  have he : extend (ρ (algebraMap ℝ R x)) = extend (C x) := by
    rw [h _,arcMap_const,extend_const]
  ext n
  apply Complex.ofReal_injective
  rw [← extend_coeff,← extend_coeff,he]

namespace Panel

variable (T : Panel A)

def divisor (ρ : R →+* Direction) (q : Letter.Pattern A → R) (i : T.I) :=
  C (Real.sqrt (T.mass q (T.pair i))) * ρ (T.root q i)

omit [DecidableEq ι] in
theorem divisor_pos (h : Realizes ρ a) (ha : IsLocalHom a) (hu : T.Positive (T.mass q))
    (i : T.I) : 0 < constantCoeff (T.divisor ρ q i) := by
  have he := T.factor_zero q (T.pair i) (hu.pair i)
  rw [divisor,map_mul,constantCoeff_C,← coeff_zero_eq_constantCoeff_apply,h.initial ha,
    root,rootAt,map_mul,Letter.Period.Magnetic.Short.Power.inverseRoot_at _ he,
    he,one_mul,mul_one]
  exact Real.sqrt_pos.mpr (hu.pair i)

omit [Fintype ι] [DecidableEq ι] in
theorem divisor_square (h : Realizes ρ a) (hu : T.Positive (T.mass q)) (i : T.I) :
    T.divisor ρ q i * T.divisor ρ q i = T.response ρ q (T.pair i) := by
  have he := T.factor_zero q (T.pair i) (hu.pair i)
  rw [divisor,mul_mul_mul_comm,← map_mul,Real.mul_self_sqrt (hu.pair i).le,
    ← map_mul ρ,root,rootAt_square he,factor,map_mul ρ,h.constant,← mul_assoc,
    ← map_mul,mul_inv_cancel₀ (hu.pair i).ne',map_one,one_mul]
  rfl

variable {I : Type} [Fintype I]

omit [Fintype ι] [DecidableEq ι] in
theorem reindex (ρ : R →+* Direction) (q : Letter.Pattern A → R) (e : I ≃ ↥T.legs) :
    T.normalized ρ q = T.prediction ρ q * ∏ i, (T.divisor ρ q (e i).val)⁻¹ := by
  unfold Panel.normalized
  refine congrArg (T.prediction ρ q * ·) ?_
  rw [← T.legs.prod_attach]
  exact (Fintype.prod_equiv e _ _ fun _ => rfl).symm

end Panel

variable {I : Type} [Fintype I] {T : ℕ → Panel A}
    {P : PowerSeries ℂ} {V : I → PowerSeries ℂ} {w : I → ℕ → Direction}

omit [DecidableEq ι] in
theorem reaches (h : Realizes ρ a) (ha : IsLocalHom a)
    (hu : ∀ᶠ j in atTop, (T j).Positive ((T j).mass q)) (e : ∀ j, I ≃ ↥(T j).legs)
    (hw : ∀ i, ∀ᶠ j in atTop, 0 < constantCoeff (w i j))
    (hV : ∀ i, ∃ r > (0:ℝ), coeff 0 (V i) = (r:ℂ))
    (hm : Tracks atTop k (fun j => (∏ i, w i j) * (T j).prediction ρ q) P)
    (hp : ∀ i, Tracks atTop k (fun j => (w i j * w i j) *
      (T j).response ρ q ((T j).pair (e j i).val)) (V i * V i)) :
    Reaches q a k T (P * ∏ i, (V i)⁻¹) := by
  let b (i : I) (j : ℕ) := (T j).divisor ρ q (e j i).val
  have hb (i : I) : ∀ᶠ j in atTop, 0 < constantCoeff (b i j) :=
    hu.mono fun j hj => (T j).divisor_pos h ha hj _
  have hh (i : I) : Tracks atTop k
      (fun j => (w i j * b i j) * (w i j * b i j)) (V i * V i) := by
    refine (hp i).replace ?_
    filter_upwards [hu] with j hj
    rw [mul_mul_mul_comm (w i j) (b i j)]
    exact congrArg ((w i j * w i j) * ·) ((T j).divisor_square h hj _).symm
  have hh' := Tracks.prod_scaled (U := V) hm (fun i _ => hw i)
    (fun i _ => hb i) (fun i _ => hV i) (fun i _ => hh i)
  refine ⟨hu,fun m hm => (hh' m hm).congr' ?_⟩
  filter_upwards [hu] with j hj
  rw [(T j).model_eq h hj,extend_coeff,(T j).reindex ρ q (e j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
