module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Plane.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Bounded
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring

/-! The near-plane bound for a low insertion is uniform over the common
reflected partition and passes to every bounded observation of the
two separated records. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical Stress MeasureTheory
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Plane
open QFTInfra.Foundation (Point radius)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Lowest)
open Annulus.Symmetry (fixedEigen)
open Recovery (Cut)
open Recovery.Strong.Magnetic (info)
open Recovery.Cell (Row)
open Plane.Projection (upper lower)
open NonGaussian (betaChi)
open Selection.Return (bin bin_probability bin_readable)
open scoped ENNReal RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    (ho : Critical.Interaction.OrthogonalLaw (normalizedLaw Q))
    {z : space Q Δ} {x e : Point 2}
    {ν : Collision.State} {S : LatticeFamily} {probe : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : probe ≠ 0) (hQ : Q ∈ clusterLaws ν S probe)

local notation "ρ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "U" => info (upper normal 0)

private theorem read_pair (c : ℕ → Cut) (j : ℕ) (M : Row j → Row j → ℝ) (ω : Field 2) :
    rowPair M (bin c j ω) (bin c j (zeroMirror ω)) =
      M (Recovery.Cell.read c j ω) (Recovery.Cell.read c j (zeroMirror ω)) := by
  classical
  simp only [rowPair,bin,ite_mul,zero_mul,mul_ite,mul_zero,one_mul,mul_one]
  simp

include hν hS hp hQ in
theorem near_table (hd₀ : 0 ≤ d) (hd : d ≤ 3) (hz : z ∈ fixedEigen s ho d) (hl : Lowest z)
    (hx : x 0 = 0) (he : e 0 = 1) (he' : radius e = 1)
    {b : Spacing} (hb : b.val ≤ 1) {κ δ C q : ℝ} {p : ℕ} (hp' : 2 ≤ p)
    (hpq : (p:ℝ).HolderConjugate q) (hκ : 0 < κ) (hκ' : κ < 1/2)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/16) (hδκ : 8*δ ≤ (16:ℝ)^(-(2+κ)/κ))
    {D : Set (Point 2)} {c : ℕ → Cut} (hc : Recovery.Block.Generates D (normalizedLaw Q) c)
    (hD : D ⊆ lower normal 0)
    (hDe : ∀ r : Spacing, r.val ≤ b.val → D ⊆ remote x (quarterAperture r))
    (hhole : ∀ j (r : Spacing), r.val ≤ b.val → ∃ f : Field 2 → Row j → ℝ,
      (∀ᵐ ω ∂ρ, ProbabilityRow (f ω)) ∧
      (∀ i, AEStronglyMeasurable[U] (fun ω => f ω i) ρ) ∧
      (∀ i, AEStronglyMeasurable[info (remote x (quarterAperture r))] (fun ω => f ω i) ρ) ∧
      lpNorm (fun ω => rowDistance (predictedRow ρ zeroRecord (bin c j) ω) (f ω))
        (ENNReal.ofReal (2*q)) ρ ≤ C*r.val^(1+κ))
    (W : Radial.Ambient Q)
    (hW : AEStronglyMeasurable[info D ⊔ info (Collision.Mirror.point 0 '' D)] W ρ)
    (hWb : ∀ᵐ ω ∂ρ, |W ω| ≤ 1) (t : Spacing) (ht : t.val ≤ δ*b.val/4) :
    |⟪emission s h d z (t.val • e+x) (halfHeight t),zeroForecast Q W⟫| ≤
      nearPlaneConstant b κ δ (8*lpNorm (realize s h z) p ρ*C^2) ‖z‖ * t.val^(-1+κ) := by
  let Z := emission s h d z (t.val • e+x) (halfHeight t)
  let K := nearPlaneConstant b κ δ (8*lpNorm (realize s h z) p ρ*C^2) ‖z‖ * t.val^(-1+κ)
  let E : Set (Radial.Ambient Q) := {X | |⟪Z,zeroForecast Q X⟫| ≤ K}
  have hE : IsClosed E :=
    isClosed_le (continuous_const.inner (zeroForecast Q).continuous).abs continuous_const
  suffices W ∈ closure E by rwa [hE.closure_eq] at this
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  let hθ := zeroMirror_preserving s hν hS hQ
  obtain ⟨j,M,hM,hclose⟩ := approximate_mirrored hθ hc W hW hWb (sq_pos_of_pos hε)
  let G (ω : Field 2) := M (Recovery.Cell.read c j ω) (Recovery.Cell.read c j (zeroMirror ω))
  have hG : MemLp G 2 ρ := MemLp.of_bound
    (((measurable_of_finite (Function.uncurry M)).comp ((Recovery.Cell.measurable_read c j).prodMk
      ((Recovery.Cell.measurable_read c j).comp hθ.measurable))).aestronglyMeasurable)
    1 (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hM _ _))
  let Y := hG.toLp G
  have heY : ⇑Y =ᵐ[ρ] G := hG.coeFn_toLp
  refine ⟨Y,?_,?_⟩
  · have hproj := table_projection s hν hS hp hQ M
      (.of_forall (bin_probability c j)) (bin_readable hc hD j) Y
      (heY.trans (.of_forall fun ω => (read_pair c j M ω).symm))
    obtain ⟨_,hnear⟩ := near_prediction s h ho hν hS hp hQ hd₀ hd hz hl hx he he' hb hp' hpq
      hκ hκ' hδ hδ' hδκ (symmetricMatrix M) (symmetricMatrix_comm M) (symmetricMatrix_bound M hM)
      (bin c j) (.of_forall (bin_probability c j)) (bin_readable hc hD j)
      (fun r hr => bin_readable hc (hDe r hr) j) (hhole j)
    have hI : ⟪Z,zeroForecast Q Y⟫ = ∫ ω, Z ω *
        rowPair (symmetricMatrix M) (predictedRow ρ zeroRecord (bin c j) ω)
          (predictedRow ρ zeroRecord (bin c j) ω) ∂ρ := by
      rw [L2.inner_def]
      simp only [Real.inner_apply,symmetricMatrix_diagonal]
      exact integral_congr_ae ((Filter.EventuallyEq.rfl : ⇑Z =ᵐ[ρ] ⇑Z).mul hproj)
    change |⟪Z,zeroForecast Q Y⟫| ≤ K
    rw [hI]
    exact hnear t ht
  · have hnorm : ‖Y-W‖^2 = ∫ ω, (W ω-G ω)^2 ∂ρ := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub Y W,heY] with ω hw hy
      rw [Real.inner_apply,hw,Pi.sub_apply,hy]
      ring
    rw [dist_comm,dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hnorm.trans_lt hclose)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
