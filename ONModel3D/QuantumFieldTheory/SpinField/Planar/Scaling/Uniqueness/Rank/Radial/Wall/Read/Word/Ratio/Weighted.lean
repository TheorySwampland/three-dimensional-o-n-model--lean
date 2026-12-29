module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Cosine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.Definition

/-! Summing a row of the angular table costs one cell mass per leg.
The inserted pair is kept at a fixed marked site until the last step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Critical.Interaction MeasureTheory Filter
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

variable {p : Fin 2 → RealTest} {z : Spacing → Spacing} {a : Spacing}
    {Ω : Finset Site} {A B b : ℝ}

private theorem rows_le (g : Fin m → RealTest) (hp : ∀ i x, 0 ≤ g i x)
    (ha : ∀ i, ∑ x ∈ Ω, price z a g i x ≤ A*b) :
    (∑ x : Fin m → Ω, ∏ i, price z a g i (x i).val) ≤ A^m * b^m := by
  rw [← Fintype.prod_sum (fun (i : Fin m) (x : Ω) => price z a g i x.val),← mul_pow,← Fin.prod_const]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun x _ => ?_) (fun i _ => ?_)
  · exact mul_nonneg (mul_nonneg (pow_nonneg a.property.le _) (z a).property.le) (hp _ _)
  rw [Finset.sum_coe_sort Ω (price z a g i)]
  exact ha i

theorem scaled_pair (ν : Thermal.Bond.State) (q : Fin m → Bool) (Ω : Finset Site)
    (x : Fin m → Ω) (y : Fin 2 → Ω) {d D E b : ℝ} (hd : 0 < d) (hb : 0 < b)
    (hy : d ≤ b^2 * corr ν (letter ![true,false] Ω y))
    (h₁ : b^(m+2) * corr ν (Thermal.Heat.Sign.charge (Fin.append q ![true,false])
      (Fin.append (fun i => (x i).val) (fun i => (y i).val))) ≤ D)
    (h₂ : b^(m+2) * corr ν (Thermal.Heat.Sign.charge (Fin.append q ![false,true])
      (Fin.append (fun i => (x i).val) (fun i => (y i).val))) ≤ E)
    (hD : 0 < D) (hE : 0 < E) :
    b^m * Replica.pair ν (letter q Ω x) (letter ![true,false] Ω y) ≤
      (D+E)/(2*d) * corr ν (letter ![true,false] Ω y) := by
  have hC : 0 ≤ (D+E)/(2*d) := by positivity
  apply le_of_mul_le_mul_left _ (pow_pos hb 2)
  rw [← mul_assoc,← pow_add,Nat.add_comm 2 m,
    mul_left_comm (b^2) ((D+E)/(2*d))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hy hC)
  rw [show (D+E)/(2*d)*d = (D+E)/2 by rw [← div_div,div_mul_cancel₀ _ hd.ne']]
  rw [pair_letters]
  dsimp only
  rw [← mul_div_assoc,mul_add]
  exact div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num)

theorem grid_priced (ν : Thermal.Bond.State) (q : Fin m → Bool) (g : Fin m → RealTest)
    (hp : ∀ i x, 0 ≤ g i x) (hB : 0 < B) (hb : 0 < b)
    (ha : ∀ i, ∑ x ∈ Ω, price z a g i x ≤ A*b)
    (hpair : ∀ y : Fin 2 → Ω, (∏ i, price z a p i (y i).val) ≠ 0 →
      0 < corr ν (letter ![true,false] Ω y) ∧
      ∀ x : Fin m → Ω, (∏ i, price z a g i (x i).val) ≠ 0 →
        b^m * Replica.pair ν (letter q Ω x) (letter ![true,false] Ω y) ≤
          B * corr ν (letter ![true,false] Ω y)) :
    Priced ν (grid z a q g Ω) (grid z a ![true,false] p Ω) (A^m * B) := by
  intro r hr
  let y := (Fintype.equivFin (Fin 2 → Ω)).symm r
  have hh := hpair y hr
  refine ⟨hh.1,?_⟩
  let w (x : Fin m → Ω) := ∏ i, price z a g i (x i).val
  let v (l : Replica.Word) := Replica.pair ν l (letter ![true,false] Ω y)
  let c := corr ν (letter ![true,false] Ω y)
  change (Replica.toTable (letter q Ω) w).read v ≤ A^m * B * c
  rw [Replica.toTable_read]
  apply le_of_mul_le_mul_left _ (pow_pos hb m)
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (g := fun x => w x * (B * c)) ?_) ?_
  · intro x _
    by_cases hx : w x = 0
    · simp only [hx,zero_mul,mul_zero,le_refl]
    rw [mul_left_comm]
    have hw : 0 ≤ w x := Finset.prod_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (pow_nonneg a.property.le _) (z a).property.le) (hp _ _)
    exact mul_le_mul_of_nonneg_left (hh.2 x hx) hw
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (rows_le g hp ha)
    (mul_nonneg hB.le hh.1.le)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
