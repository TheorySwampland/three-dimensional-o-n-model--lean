module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the finite lattice return estimate before weak passage.
Away from the small-height range, the same power bound follows
from the quadratic norm of the physical insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point radius)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Lowest)
open Annulus.Symmetry (fixedEigen)
open Recovery (Cut)
open Recovery.Strong.Magnetic (info)
open Recovery.Cell (information)
open Selection.Return (holeCenter meshBin limit_finite_prediction)
open StatisticalMechanics
open Plane.Projection (lower)
open NonGaussian (betaChi)
open scoped Topology ENNReal RealInnerProductSpace

def finiteHoleBound (ν : Collision.State) (S : LatticeFamily) (w : Spacing → Spacing)
    (a : ℕ → Spacing) (c : ℕ → Cut) (j : ℕ) (x : Point 2) (r : Spacing)
    (C b ε : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ᶠ m in atTop, lpNorm (fun σ =>
    rowDistance (predictedRow ν.toMeasure
      (information (Stiffness.Markov.level 0 0 ∩ (box m : Set Site)))
      (meshBin S w (a n) c j) σ)
      (predictedRow ν.toMeasure
        (information (Selection.Return.record (holeCenter (a n) x) ⌊r.val/(a n).val⌋₊ (box m) : Set Site))
        (meshBin S w (a n) c j) σ)) 2 ν.toMeasure ≤ C*(r.val/b)^(1+ε)

def heightConstant {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    (z : space Q Δ) (p : ℕ) (b : Spacing) (κ δ C q : ℝ) :=
  nearPlaneConstant b κ δ
    (8 * lpNorm (realize s h z) p (normalizedLaw Q).toMeasure * (2*C^(1/q)/b.val^(1+κ))^2) ‖z‖ +
    8*‖z‖*(δ*b.val/4)^(-2-κ)

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    (ho : Critical.Interaction.OrthogonalLaw (normalizedLaw Q))
    {z : space Q Δ} {x e : Point 2} {ν : Collision.State} {S : LatticeFamily} {probe : RealTest}
    {w : Spacing → Spacing} {a : ℕ → Spacing}

local notation "ρ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

theorem bounded_height_of_finite (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : probe ≠ 0) (hQ : Q ∈ clusterLaws ν S probe) (ha : Vanishing a)
    (hlim : Tendsto (fun n => law ν S w (a n)) atTop (𝓝 (normalizedLaw Q)))
    (hn : ρ ≠ Measure.dirac (0 : Field 2))
    (hz : z ∈ fixedEigen s ho 3) (hl : Lowest z) (hx : x 0 = 0)
    (he : e 0 = 1) (he' : radius e = 1)
    {b : Spacing} (hb : b.val ≤ 1) {κ δ C ε q : ℝ} {p : ℕ} (hp' : 2 ≤ p)
    (hpq : (p:ℝ).HolderConjugate q) (hq : 1 ≤ q)
    (hκ : 0 < κ) (hκ' : κ < 1/2) (hκq : 1+κ ≤ (1+ε)/q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/16) (hδκ : 8*δ ≤ (16:ℝ)^(-(2+κ)/κ)) (hC : 0 ≤ C)
    {D : Set (Point 2)} {c : ℕ → Cut} (hc : Recovery.Block.Generates D (normalizedLaw Q) c)
    (hD : D ⊆ lower normal 0)
    (hDe : ∀ r : Spacing, r.val ≤ b.val → D ⊆ remote x (quarterAperture r))
    (hR : ∀ j (r : Spacing), r.val ≤ b.val → finiteHoleBound ν S w a c j x r C b.val ε)
    (W : Radial.Ambient Q)
    (hW : AEStronglyMeasurable[info D ⊔ info (Collision.Mirror.point 0 '' D)] W ρ)
    (hWb : ∀ᵐ ω ∂ρ, |W ω| ≤ 1) (t : Spacing) :
    |⟪insertion s h z (t.val • e+x) (halfHeight t),zeroForecast Q W⟫| ≤
      heightConstant s h z p b κ δ C q * t.val^(-1+κ) := by
  let F := 2*C^(1/q)/b.val^(1+κ)
  let N := 8 * lpNorm (realize s h z) p ρ * F^2
  let K := nearPlaneConstant b κ δ N ‖z‖
  let L := 8*‖z‖*(δ*b.val/4)^(-2-κ)
  let Z := insertion s h z (t.val • e+x) (halfHeight t)
  have hN : 0 ≤ N := mul_nonneg (mul_nonneg (by norm_num) lpNorm_nonneg) (sq_nonneg _)
  have hb0 : 0 < b.val := b.property
  have hK : 0 ≤ K := by
    have hg : 0 ≤ 1-(2:ℝ)^(-1+κ) := sub_nonneg.mpr (by
      rw [← Real.rpow_zero (2:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hκ']))
    change 0 ≤ nearPlaneConstant b κ δ N ‖z‖
    unfold nearPlaneConstant
    positivity
  have ht0 : 0 < t.val := t.property
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hpow : 0 ≤ t.val^(-1+κ) := Real.rpow_nonneg ht0.le _
  change |⟪Z,zeroForecast Q W⟫| ≤ (K+L)*t.val^(-1+κ)
  by_cases ht : t.val ≤ δ*b.val/4
  · have hsmall := near_bounded_table s h ho hν hS hp hQ hz hl hx he he' hb hp' hpq
      hκ hκ' hδ hδ' hδκ hc hD hDe
      (fun j r hr => limit_finite_prediction hν hS ha hlim hn hc j hC hb0 hr hq hκq (hR j r hr))
      W hW hWb t ht
    exact hsmall.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) hpow)
  have h₂ : ‖W‖ ≤ 1 := by
    have hWn : ∀ᵐ ω ∂ρ, ‖W ω‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hWb
    have ht' := Lp.norm_le_of_ae_bound (show (0:ℝ) ≤ 1 by norm_num) hWn
    have hprob : measureUnivNNReal ρ = 1 := by
      apply ENNReal.coe_injective
      rw [coe_measureUnivNNReal,ENNReal.coe_one,measure_univ]
    simpa [hprob] using ht'
  have hZ : ‖Z‖ = (8*‖z‖)*t.val^(-(3:ℝ)) := by
    rw [show Z = insertion s h z (t.val • e+x) (halfHeight t) from rfl,insertion_norm,
      Real.rpow_neg ht0.le,show (3:ℝ) = (↑(3:ℕ):ℝ) from rfl,Real.rpow_natCast]
    change ((t.val/2)^3)⁻¹*‖z‖ = _
    rw [div_pow,inv_div,div_eq_mul_inv]
    ring
  have hs : t.val^(-2-κ) ≤ (δ*b.val/4)^(-2-κ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (le_of_lt (lt_of_not_ge ht)) (by linarith only [hκ])
  calc
    _ ≤ ‖Z‖ * ‖zeroForecast Q W‖ := abs_real_inner_le_norm ..
    _ ≤ ‖Z‖ * 1 := mul_le_mul_of_nonneg_left ((Projection.bound zeroRecord_le _).trans h₂) (norm_nonneg _)
    _ = (8*‖z‖)*t.val^(-2-κ)*t.val^(-1+κ) := by
      rw [mul_one,hZ,mul_assoc (8*‖z‖),← Real.rpow_add ht0,show -2-κ+(-1+κ) = -(3:ℝ) by ring]
    _ ≤ L*t.val^(-1+κ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) hpow
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) hpow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
