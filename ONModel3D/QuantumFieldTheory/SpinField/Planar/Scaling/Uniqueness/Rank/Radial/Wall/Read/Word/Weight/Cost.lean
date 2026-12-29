module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Weight.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Sum

/-! A lattice square bound for the retained terms in a replica insertion.
The constant depends only on the row norm, the separation bound and
the single-cell prices, hence is independent of the observation radius. -/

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

variable {p : Fin 2 → Site → ℝ} {c L B : ℝ}

def allowance (m : ℕ) (D B M L c : ℝ) :=
  Real.sqrt (Layout.index (Fin m) (Fin 2) D * ((M^m)^2 * B^m) *
    ((L^2/c)^4 * (3*B^4)^2 + (L^2/c)^4 * (3*B^4)^2))

private theorem norm_sq (ν : Thermal.Bond.State) (Y : Thermal.Bond.Observable) :
    ‖vector ν Y‖^2 = ∫ σ, Y σ ^ 2 ∂ν.toMeasure := by
  rw [← real_inner_self_eq_norm_sq,vector,ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply,star_trivial,sq]

theorem allowance_bound (hν : IsFreeBoundaryState betaChi ν) (q : Fin m → Bool)
    (hs : Separated ν b c D (Fin.append r p)) (hb : 0 < b) (hc : 0 < c)
    (hD : 1 ≤ D) (hw : ∀ x, 0 ≤ w x) (hu : (∑ x, w x) ≤ 1)
    (hB : 1 ≤ B) (ht : Replica.Cycle.Row w
      (fun x y => 1+b*b*twoPoint ν (x.val-y.val)) B)
    (hM : 0 ≤ M) (hr : ∀ i x, 0 ≤ r i x)
    (hm : ∀ i (x : Ω), r i x.val ≤ b * (M * w x))
    (hL : 0 ≤ L) (hp : ∀ i x, 0 ≤ p i x)
    (hl : ∀ i (x : Ω), p i x.val ≤ b * (L * w x)) :
    ‖vector ν (positivePart ν (ordinary ν b (M^m) w q r).table
      (inserted ν b (L^2/c) w ![true,false] p).table)‖ ≤ allowance m D B M L c := by
  have ha : Active ν := ⟨_,⟨betaChi_pos,le_rfl⟩,free_unique hν
    (XY.freeState_free betaChi_pos.le)⟩
  let X := ordinary ν b (M^m) w q r
  let Y := inserted ν b (L^2/c) w ![true,false] p
  have hX : X.Ready ν b D 1 := ordinary_ready q (hs.left ha hD) hr hw hM hm
  have hY : Y.Ready ν b D 2 := inserted_ready ![true,false] (hs.right ha hD) hb hc
    hp hw hL hl (hs.lower hν)
  have h₁ : X.pairCost ≤ (M^m)^2 * B^m := by
    simpa only [Fintype.card_fin] using X.pairCost_le (C := M^m) (fun _ _ => rfl)
      hw hu (fun _ => rfl) (fun _ _ _ => rfl) ht
  have h₂ (s : Bool) : Y.squareCost s ≤ (L^2/c)^4 * (3*B^4)^2 := by
    simpa only [Fintype.card_fin] using Y.squareCost_le (C := L^2/c) (fun _ _ => rfl)
      hw hu (fun _ => rfl) (fun _ _ _ => rfl) ht s hB
  have hi := Layout.index_nonneg (Fin m) (Fin 2) hD
  have hz := mul_nonneg hi hX.pair_nonneg
  unfold allowance
  apply Real.le_sqrt_of_sq_le
  rw [norm_sq]
  exact (Replica.Weight.positive_bound ha hb.le hX hY hs.apart).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hi) (add_le_add (h₂ false) (h₂ true))
      (add_nonneg (hY.square_nonneg false) (hY.square_nonneg true))
      (hz.trans (mul_le_mul_of_nonneg_left h₁ hi)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
