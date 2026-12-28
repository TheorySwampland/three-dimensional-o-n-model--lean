module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Word

/-! # The completed reflection space and the linear inner insertion -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {θ : ι → ι} {Δ B : ℝ} {k m : ℕ}

open Multipole.Jet (Section Good)
open Tower.Charge (Realization)
open Tower.Charge.Chart (value)
local notation "p₀" => basis 2
local notation "e₂" => (axis (d := 2) 2)

variable [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E}
    {v w : Point 2} (F : Realization P Δ B)

open UniformSpace
open Tower.Charge.Magnetic.Mirror (PositiveForm)

theorem form : PositiveForm (gram F.kernel F.mirror) :=
  positive P.free F.readings.growing F.joint F.mirror_eq

abbrev Hilbert := Completion (form F).Space

def vector (a : Row F.Label) : Hilbert F := (form F).point a

theorem inner_vector (a b : Row F.Label) :
    ⟪vector F a,vector F b⟫_ℝ = gram F.kernel F.mirror a b :=
  (Completion.inner_coe ((form F).point a) ((form F).point b)).trans
    ((form F).inner_point a b)

private theorem first_update (a b c : ι) (l : Fin m → ι) :
    Function.update (Fin.append ![a,b] l) (Fin.castAdd m (0 : Fin 2)) c =
      Fin.append ![c,b] l := by
  funext i
  cases i using Fin.addCases with
  | left j =>
    by_cases h : j = 0
    · subst j
      rw [Function.update_self,Fin.append_left]
      rfl
    rw [Function.update_of_ne (Fin.castAdd_inj.not.mpr h),Fin.append_left,Fin.append_left]
    fin_cases j
    · exact (h rfl).elim
    rfl
  | right j =>
    have h : Fin.natAdd 2 j ≠ Fin.castAdd m (0 : Fin 2) := by
      simp only [ne_eq,Fin.ext_iff,Fin.val_natAdd,Fin.val_castAdd]
      omega
    rw [Function.update_of_ne h,Fin.append_right,Fin.append_right]

theorem inner_pair_linear (c : Fin 2) (hv : Good v) (b : Row F.Label) :
    IsLinearMap ℝ (fun x : P.carrier => ⟪vector F (pairRow F c x hv),vector F b⟫_ℝ) := by
  have h := Tower.Charge.word_linear (P := P.quotient) F.joint F.readings.growing
    (ρ := fun x : P.carrier => F.point x.val) (fun x => F.point_eq _)
    (Fin.append ![F.point 0,F.spin c] (F.mirror ∘ b.letter))
    (Fin.castAdd b.count (0 : Fin 2)) (joint (pairRow F c 0 hv) b)
  simp only [first_update] at h
  simp only [inner_vector]
  exact h

def pairVector (c : Fin 2) (hv : Good v) : P.carrier →ₗ[ℝ] Hilbert F where
  toFun x := vector F (pairRow F c x hv)
  map_add' x y := by
    let u (x : P.carrier) := vector F (pairRow F c x hv)
    have h (a : Row F.Label) : ⟪u (x+y) - (u x+u y),vector F a⟫_ℝ = 0 := by
      rw [inner_sub_left,inner_add_left,sub_eq_zero]
      exact (inner_pair_linear F c hv a).map_add x y
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change ⟪u (x+y) - (u x+u y),u (x+y) - (u x+u y)⟫_ℝ = 0
    rw [inner_sub_right,inner_add_right,h,h,h]
    simp
  map_smul' r x := by
    let u (x : P.carrier) := vector F (pairRow F c x hv)
    have h (a : Row F.Label) : ⟪u (r • x) - r • u x,vector F a⟫_ℝ = 0 := by
      rw [inner_sub_left,real_inner_smul_left,sub_eq_zero]
      exact (inner_pair_linear F c hv a).map_smul r x
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change ⟪u (r • x) - r • u x,u (r • x) - r • u x⟫_ℝ = 0
    rw [inner_sub_right,real_inner_smul_right,h,h]
    simp

open scoped Classical in
def raw (c : Fin 2) : P.carrier →ₗ[ℝ] Point 2 → Hilbert F :=
  LinearMap.pi fun v => if hv : Good v then scale Δ v • pairVector F c hv else 0

theorem raw_good (c : Fin 2) (x : P.carrier) (hv : Good v) :
    raw F c x v = scale Δ v • vector F (pairRow F c x hv) := by
  rw [raw,LinearMap.pi_apply,dite_eq_left hv]
  rfl

theorem raw_bad (c : Fin 2) (x : P.carrier) (hv : ¬Good v) :
    raw F c x v = 0 := by
  rw [raw,LinearMap.pi_apply,dite_eq_right hv]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical
end
