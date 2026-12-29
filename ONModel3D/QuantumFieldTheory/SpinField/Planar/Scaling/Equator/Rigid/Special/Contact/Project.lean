module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Far

/-! A common scalar projection for each boundary profile. Summation
over the puncture costs only a fixed volume factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical NonGaussian QFTInfra.Foundation Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate
open Discrete (Raw moment)
open Thermal.Dose.Transport (magnet magnet_pos)
open Trace (Motion)
open Trace.Motion (special)
open Ward.Detector (point)

variable {ν : Mesh.Grid.Law} {m n R : ℕ} {U : Raw} {a : Spacing} {E X : ℝ}

theorem project (hν : IsFreeBoundaryState betaChi ν) :
    ∃ B D κ : ℝ, 1 ≤ B ∧ 1 ≤ D ∧ 0 < κ ∧
    ∀ {m : ℕ} {U : Raw} {E : ℝ} (a : Spacing), 1 ≤ m → 0 ≤ E →
      (∀ i j, IsScalarProbe (fun ω => U ω i j)) →
      (∀ i j, DependsOn (fun ω => U ω i j) (box m : Set Site)) →
      (∀ i j, prediction (fun ω => U ω i j) m ≤ E / (m:ℝ)^3) →
      ∃ c : (Fin 3 → Site → ℝ) → ℝ,
      ∀ {R n : ℕ} (l : Fin n → Fin 2) (x : Fin n → Site) (k : Fin n),
        B * m ≤ R → Apart x R → ∀ (f : Fin 3 → Site → ℝ) (X : ℝ), 0 ≤ X →
        (∀ z ∈ offsets (64*m), ∀ i j, |kernel a (64*m) f i j z| ≤ X) →
        |shell ν a U l x (64*m) (x k) f - c f * spinMoment ν l x| ≤
          9 * 300^3 * X * (B * E * ((4096*(m:ℝ))/R)^κ * (D * magnet ν R)^n) := by
  obtain ⟨B,D,κ,hB,hD,hκ,h⟩ := entries hν
  refine ⟨B,D,κ,hB,hD,hκ,?_⟩
  intro m U E a hm hE hU hd hp
  obtain ⟨b,hb⟩ := h hm hU hd hp
  let c (f : Fin 3 → Site → ℝ) :=
    ∑ z ∈ offsets (64*m), ∑ j, ∑ i, kernel a (64*m) f i j z * b i j z
  refine ⟨c,?_⟩
  intro R n l x k hR hx f X hX hf
  have hpos : 0 < (R:ℝ) :=
    lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le hB) (Nat.cast_pos.mpr hm)) hR
  have hmag := magnet_pos hν (Nat.cast_pos.mp hpos)
  have hY : 0 ≤ B * E * ((4096*(m:ℝ))/R)^κ * (D * magnet ν R)^n := by positivity
  let F (i j : Fin 3) (z : Site) :=
    moment ν l x (fun ω => U ω i j) (x k+z) - b i j z * spinMoment ν l x
  have hu := shell_bound hm hX hY _ F hf (hb l x k hR hx)
  simpa only [F,c,shell,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,mul_assoc] using hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
