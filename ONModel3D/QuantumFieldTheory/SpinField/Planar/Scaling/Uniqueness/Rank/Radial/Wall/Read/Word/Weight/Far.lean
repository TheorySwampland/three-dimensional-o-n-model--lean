module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Mass.Geometry

/-! Exterior measurability for the positive part of a marked word.
The support restriction is needed only on rows with nonzero weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical MeasureTheory Filter
open Critical.Interaction hiding radius
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond.Single
open Stress (magneticExtension)
open Stress.Multiple.Expansion.Window
open Stress.Shear.Net.Window (Atom radial radial_eq interior_of_valid)
open Equator.Rigid (normalizedKernel)
open Equator.Law (dimension)
open Thermal.Dose.Neutral.Fourier (Label cosine product leg)
open Thermal.Dose.Leg (Geometry)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {m k : ℕ} {g : Fin m → RealTest} {s : Spacing}

open Thermal.Infrared hiding sample
open Thermal.Bond (D D_pos)
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

open NonGaussian.Dipole (corr)

open Stress.Geometry (interaction_radius)
open Thermal.Bond (ball width)

variable {n : ℕ}

private def Outer (n : ℕ) (s : Spacing) (B : Replica.Table) : Prop :=
  ∀ i, B.weight i ≠ 0 → ∀ σ τ : SpinConfiguration 2,
    (∀ x ∉ ball (width (s.val/8) n), σ x = τ x) →
    B.word i (fun x => XY.point (σ x)) = B.word i (fun x => XY.point (τ x))

private theorem far_price (Δ : ℝ) (s : Spacing) (hn : 0 < n) (z : Spacing → Spacing)
    (hg : Valid g) (k : Fin m) (x : Site)
    (hx : price z (reciprocal n hn) (image Δ s g) k x ≠ 0) :
    x ∉ ball (width (s.val/8) n) := by
  intro hi
  have hh : Interaction.radius (fun j => (reciprocal n hn).val * (x j:ℝ)) ≤ s.val/4 := by
    rw [Thermal.Bond.radius_sample,div_le_iff₀ (Nat.cast_pos.mpr hn)]
    refine (Thermal.Bond.mem_ball.mp hi).le.trans ?_
    have hp : 0 < s.val := s.property
    unfold Thermal.Bond.width
    nlinarith only [hp,show 0 < (n:ℝ) from Nat.cast_pos.mpr hn]
  rw [price,samplePoint_inverseMesh] at hx
  exact hh.not_gt ((specimen_support (Classical.arbitrary (FieldLaw 2)) Δ s
    (entry (fun _ => 0) hg)).2 k (subset_tsupport _ (mul_ne_zero_iff.mp hx).2))

private theorem grid_outer (Δ : ℝ) (s : Spacing) (hn : 0 < n) (z : Spacing → Spacing)
    (q : Fin m → Bool) (hg : Valid g) (Ω : Finset Site) :
    Outer n s (grid z (reciprocal n hn) q (image Δ s g) Ω) := by
  intro i hi σ τ h
  let x := (Fintype.equivFin (Fin m → Ω)).symm i
  have hw (k : Fin m) :
      price z (reciprocal n hn) (image Δ s g) k (x k).val ≠ 0 :=
    fun hz => hi (Finset.prod_eq_zero (Finset.mem_univ k) hz)
  let f (k : Fin m) := if q k then XY.evaluation (x k).val else (XY.evaluation (x k).val)⁻¹
  let u := fun i => XY.point (σ i)
  let v := fun i => XY.point (τ i)
  change (∏ k, f k) u = (∏ k, f k) v
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | @insert k J hk ih =>
    have he : f k u = f k v := by
      have he' := h (x k) (far_price Δ s hn z hg k _ (hw k))
      simp only [f]
      split
      · exact congrArg XY.point he'
      exact congrArg (fun y => (XY.point y)⁻¹) he'
    rw [Finset.prod_insert hk,ContinuousMonoidHom.mul_apply,ContinuousMonoidHom.mul_apply,ih,he]

private theorem outer_part (ν : Thermal.Bond.State) {B A : Replica.Table}
    (hB : Outer n s B) (hA : Outer n s A) :
    Far n s (positivePart ν B (adjust ν A)) := by
  intro σ τ h
  simp only [positivePart,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    ContinuousMap.add_apply,ContinuousMap.mul_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  by_cases hk : B.weight k = 0
  · simp [hk]
  by_cases hi : A.weight i = 0
  · simp [adjust,hi]
  by_cases hj : A.weight j = 0
  · simp [adjust,hj]
  have hb := hB k hk σ τ h
  have hl := hA i hi σ τ h
  have hr := hA j hj σ τ h
  simp only [adjust,Replica.cosine,ContinuousMap.coe_mk,ContinuousMonoidHom.mul_apply,
    show ∀ (q p : Replica.Word) t, (q / p) t = q t / p t from fun _ _ _ => rfl,hb,hl,hr]

theorem outside_part (ν : Thermal.Bond.State) (Δ : ℝ) (s : Spacing)
    {n : ℕ} (hn : 0 < n) (z : Spacing → Spacing) (q : Fin m → Bool)
    (hg : Valid g) {p : Fin 2 → RealTest} (hp : Valid p) (Ω : Finset Site) :
    Far n s (positivePart ν (grid z (reciprocal n hn) q (image Δ s g) Ω)
      (adjust ν (grid z (reciprocal n hn) ![true,false] (image Δ s p) Ω))) :=
  outer_part ν (grid_outer Δ s hn z q hg Ω) (grid_outer Δ s hn z _ hp Ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
