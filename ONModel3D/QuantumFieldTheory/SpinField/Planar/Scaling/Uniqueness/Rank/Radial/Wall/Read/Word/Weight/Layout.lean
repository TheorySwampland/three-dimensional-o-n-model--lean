module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Layout

/-! Keep a separate support for each leg, even though all assignments
are indexed on one common lattice box. Both the ordinary and adjusted
tables have a product bound in the same site weights. -/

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

variable {n : ℕ}

local notation "rad" => Thermal.Bond.width

open Replica.Weight (Layout Apart Region kernel kernel_symm)
open NonGaussian.Dipole (corr)
open NonGaussian (twoPoint)
open Thermal.Length.Return (Active)

variable {Ω : Finset Site} {w : Ω → ℝ} {q : Fin m → Bool} {b D M C : ℝ}
    {r : Fin m → Site → ℝ} {a : Spacing} {z : Spacing → Spacing}

def support (r : Fin m → Site → ℝ) (i : Fin m) := {x | r i x ≠ 0}

def links (ν : Thermal.Bond.State) (b : ℝ) (_ : Fin m) (x y : Site) :=
  1 + b*b*twoPoint ν (x-y)

def ordinary (ν : Thermal.Bond.State) (b C : ℝ) (w : Ω → ℝ)
    (q : Fin m → Bool) (r : Fin m → Site → ℝ) : Layout (Fin m) (Fin m → Ω) where
  q := q
  x x i := (x i).val
  weight x := ∏ i, r i (x i).val
  cost x := C * ∏ i, w (x i)
  region := support r
  edge := links ν b

def inserted (ν : Thermal.Bond.State) (b C : ℝ) (w : Ω → ℝ)
    (q : Fin 2 → Bool) (r : Fin 2 → Site → ℝ) : Layout (Fin 2) (Fin 2 → Ω) :=
  { ordinary ν b C w q r with
    weight := fun x => (∏ i, r i (x i).val) / corr ν (letter q Ω x) }

theorem ordinary_table (ν : Thermal.Bond.State) (b C : ℝ) (w : Ω → ℝ)
    (q : Fin m → Bool) (z : Spacing → Spacing) (a : Spacing) (g : Fin m → RealTest) :
    (ordinary ν b C w q (price z a g)).table = grid z a q g Ω := rfl

theorem inserted_table (ν : Thermal.Bond.State) (b C : ℝ) (w : Ω → ℝ)
    (q : Fin 2 → Bool) (z : Spacing → Spacing) (a : Spacing) (g : Fin 2 → RealTest) :
    (inserted ν b C w q (price z a g)).table = adjust ν (grid z a q g Ω) := rfl

theorem links_region (hν : Active ν) (hD : 1 ≤ D)
    (h : ∀ i j, i ≠ j → Apart ν b D (support r i) (support r j)) :
    Region ν b D (support r) (links ν b) := by
  refine ⟨hD,h,fun _ x y => ?_,fun _ x y => ?_,fun _ x y _ _ => ?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg (mul_self_nonneg _) (hν.twoPoint_nonneg _))
  · exact congrArg (1 + ·) (kernel_symm hν b x y)
  exact le_add_of_nonneg_left zero_le_one

theorem ordinary_ready (q : Fin m → Bool) (hr : Region ν b D (support r) (links ν b))
    (hn : ∀ i x, 0 ≤ r i x) (hw : ∀ x, 0 ≤ w x)
    (hM : 0 ≤ M) (h : ∀ i (x : Ω), r i x.val ≤ b * (M * w x)) :
    (ordinary ν b (M^m) w q r).Ready ν b D 1 := by
  refine ⟨hr,?_,?_,?_,fun x => ?_⟩
  · intro x hx i
    change (∏ i, r i (x i).val) ≠ 0 at hx
    exact Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i)
  · intro x
    change 0 ≤ ∏ i, r i (x i).val
    exact Finset.prod_nonneg fun _ _ => hn _ _
  · intro x
    change 0 ≤ M^m * ∏ i, w (x i)
    exact mul_nonneg (pow_nonneg hM _) (Finset.prod_nonneg fun _ _ => hw _)
  simp only [ordinary,Fintype.card_fin,Nat.mul_one]
  exact (Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => hn i (x i).val)
    (fun i _ => h i (x i))).trans_eq
    (by simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin])

theorem inserted_ready {c : ℝ} {r : Fin 2 → Site → ℝ} (q : Fin 2 → Bool)
    (hr : Region ν b D (support r) (links ν b)) (hb : 0 < b) (hc : 0 < c)
    (hn : ∀ i x, 0 ≤ r i x) (hw : ∀ x, 0 ≤ w x)
    (hM : 0 ≤ M) (h : ∀ i (x : Ω), r i x.val ≤ b * (M * w x))
    (he : ∀ x : Fin 2 → Ω, (∀ i, r i (x i).val ≠ 0) →
      c ≤ b^2 * corr ν (letter q Ω x)) :
    (inserted ν b (M^2/c) w q r).Ready ν b D 2 := by
  have hp := ordinary_ready q hr hn hw hM h
  have hcost (x : Fin 2 → Ω) : 0 ≤ M^2/c * ∏ i, w (x i) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => hw _)
  refine ⟨hr,?_,?_,hcost,?_⟩
  · intro x hx i
    refine hp.inside x ?_ i
    intro hz
    apply hx
    change (∏ i, r i (x i).val) = 0 at hz
    simp only [inserted,hz,zero_div]
  · intro x
    by_cases hx : (∏ i, r i (x i).val) = 0
    · simp only [inserted,hx,zero_div,le_refl]
    have hq := he x (fun i => Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _))
    exact div_nonneg (hp.positive x)
      (pos_of_mul_pos_right (hc.trans_le hq) (sq_nonneg _)).le
  intro x
  simp only [inserted,ordinary,Fintype.card_fin]
  by_cases hx : (∏ i, r i (x i).val) = 0
  · rw [hx,zero_div]
    exact mul_nonneg (by positivity) (hcost x)
  have hq := he x (fun i => Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _))
  rw [div_le_iff₀ (pos_of_mul_pos_right (hc.trans_le hq) (sq_nonneg _))]
  have hu := hp.bound x
  simp only [ordinary,Fintype.card_fin,Nat.mul_one] at hu
  refine hu.trans ?_
  have hh := mul_le_mul_of_nonneg_left hq (mul_nonneg (sq_nonneg b) (hcost x))
  exact le_trans (le_of_eq (by field_simp : b^2 * (M^2 * ∏ i, w (x i)) =
    b^2 * (M^2/c * ∏ i, w (x i)) * c)) (hh.trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
