module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Weight.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Weight.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Weight.Box

/-! A common box and its subprobability cell weights control the square
sample for every fixed pair of smooth, mutually disjoint windows. -/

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

open Equator.Rigid (Measured)

variable {p : Fin 2 → RealTest}

theorem price_append (z : Spacing → Spacing) (a : Spacing) (Δ : ℝ) (s : Spacing)
    (g : Fin m → RealTest) (p : Fin 2 → RealTest) :
    price z a (image Δ s (Fin.append g p)) =
      Fin.append (price z a (image Δ s g)) (price z a (image Δ s p)) := by
  funext i x
  cases i using Fin.addCases <;> simp only [price,image,Fin.append_left,Fin.append_right]

theorem price_nonneg (z : Spacing → Spacing) (a : Spacing) (Δ : ℝ) (s : Spacing)
    (hg : Valid g) (hp : ∀ i x, 0 ≤ g i x) (i : Fin m) (x : Site) :
    0 ≤ price z a (image Δ s g) i x :=
  mul_nonneg (mul_nonneg (pow_nonneg a.property.le _) (z a).property.le)
    ((image_window Δ s hg hp i).2 _)

def boxes (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (J : ℝ) (j i : ℕ) :=
  boxAt (clock j) (reciprocal (u i) (hu i)) J

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (h : Realizes ν S f u Q) (hh : 0 < gain Q)
    (q : Fin m → Bool) (hg : Valid g) (hp : Valid p) (hv : Valid (Fin.append g p))
    (hgn : ∀ i x, 0 ≤ g i x) (hpn : ∀ i x, 0 ≤ p i x)
    {J : ℝ} (hJ : 0 < J) :
    ∃ C > (0:ℝ), ∀ j : ℕ, ∀ᶠ i in atTop,
      let B := frame ν S f Q hh h.pos q g (boxes u h.pos J) j i
      let P := frame ν S f Q hh h.pos ![true,false] p (boxes u h.pos J) j i
      ‖vector ν (positivePart ν B (adjust ν P))‖ ≤ C := by
  obtain ⟨c,D,hc,hD,he⟩ := separated hν hS hf hw h hh hv
  obtain ⟨B,hB,ht⟩ := row hν hS hf hw h hh hJ
  obtain ⟨M,hM,hm⟩ := cell_bound hg (dimension f Q) hJ
  obtain ⟨L,hL,hl⟩ := cell_bound hp (dimension f Q) hJ
  refine ⟨max 1 (allowance m D (1+B) M L c),zero_lt_one.trans_le (le_max_left ..),fun j => ?_⟩
  filter_upwards [he j,ht j] with i hi hi'
  dsimp only at hi hi' ⊢
  rw [price_append] at hi
  let s := clock j
  let a := reciprocal (u i) (h.pos i)
  let z := scale ν S f Q hh
  let b := (z a).val * s.val ^ dimension f Q
  have hb : 0 < b := mul_pos (z a).property (Real.rpow_pos_of_pos s.property _)
  obtain ⟨h₁,h₂,h₃⟩ := hi'
  have h₄ : Replica.Cycle.Row (unitWeight s a J)
      (fun x y => 1+b*b*twoPoint ν (x.val-y.val)) (1+B) :=
    ⟨by positivity,h₃.entry,fun x => (h₃.row x).trans
      (Real.rpow_le_rpow hB.le (le_add_of_nonneg_left zero_le_one) (by norm_num))⟩
  exact (allowance_bound hν q hi hb hc hD h₁ h₂ (le_add_of_nonneg_right hB.le) h₄
    hM.le (price_nonneg z a _ s hg hgn) (hm z a s)
    hL.le (price_nonneg z a _ s hp hpn) (hl z a s)).trans (le_max_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
