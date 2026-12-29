module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Zero
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Project a finite two-sided table to the common record.
Reflection identifies the two predicted rows, so only the
symmetric part of the payoff matrix contributes. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical MeasureTheory
open Equator.Rigid (normalizedLaw)
open Recovery.Strong.Magnetic (info info_le)
open Plane.Projection (upper lower)
open NonGaussian (betaChi)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    {ι : Type*} [Fintype ι]

local notation "ρ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "U" => info (upper normal 0)
local notation "V" => info (lower normal 0)

include hp in
private theorem reflection_projection (X : Radial.Ambient Q) :
    zeroForecast Q (Projection.pull (zeroMirror_preserving s hν hS hQ) X) = zeroForecast Q X := by
  let K := Projection.pull (zeroMirror_preserving s hν hS hQ)
  apply ext_inner_right ℝ
  intro Y
  change ⟪zeroForecast Q (K X), Y⟫ = ⟪zeroForecast Q X,Y⟫
  calc
    _ = ⟪K X,zeroForecast Q Y⟫ := Projection.symmetric zeroRecord_le _ _
    _ = ⟪K X,K (zeroForecast Q Y)⟫ := by rw [show K (zeroForecast Q Y) = _ from
      zero_fixed s hν hS hp hQ Y]
    _ = ⟪X,zeroForecast Q Y⟫ := K.inner_map_map _ _
    _ = _ := (Projection.symmetric zeroRecord_le X Y).symm

include s hν hS hp hQ in
theorem prediction_reflect {F : Field 2 → ℝ} (hF : MemLp F 2 ρ) :
    ρ[F ∘ zeroMirror | zeroRecord] =ᵐ[ρ] ρ[F | zeroRecord] := by
  let X := hF.toLp F
  let hm := zeroMirror_preserving s hν hS hQ
  let Y := Projection.pull hm X
  have hY : ⇑Y =ᵐ[ρ] F ∘ zeroMirror :=
    (Lp.coeFn_compMeasurePreserving X hm).trans (hm.quasiMeasurePreserving.ae_eq_comp hF.coeFn_toLp)
  calc
    _ =ᵐ[ρ] ρ[⇑Y | zeroRecord] := condExp_congr_ae hY.symm
    _ =ᵐ[ρ] ⇑(zeroForecast Q Y) := (Projection.represents zeroRecord_le Y).symm
    _ =ᵐ[ρ] ⇑(zeroForecast Q X) := .of_eq (congrArg (fun W : Radial.Ambient Q => (W : Field 2 → ℝ))
      (reflection_projection s hν hS hp hQ X))
    _ =ᵐ[ρ] ρ[⇑X | zeroRecord] := Projection.represents zeroRecord_le X
    _ =ᵐ[ρ] _ := condExp_congr_ae hF.coeFn_toLp

include s hν hS hp hQ in
theorem table_projection (M : ι → ι → ℝ) {A : Field 2 → ι → ℝ}
    (hA : ∀ᵐ ω ∂ρ, ProbabilityRow (A ω))
    (hm : ∀ i, AEStronglyMeasurable[V] (fun ω => A ω i) ρ)
    (W : Radial.Ambient Q)
    (hW : ⇑W =ᵐ[ρ] fun ω => rowPair M (A ω) (A (zeroMirror ω))) :
    ⇑(zeroForecast Q W) =ᵐ[ρ] fun ω =>
      rowPair M (predictedRow ρ zeroRecord A ω) (predictedRow ρ zeroRecord A ω) := by
  classical
  let hθ := zeroMirror_preserving s hν hS hQ
  let a (i : ι) (ω : Field 2) := A ω i
  let b (i : ι) := a i ∘ zeroMirror
  have ha (i : ι) : MemLp (a i) 2 ρ := by
    refine MemLp.of_bound ((hm i).mono (info_le _)) 1 ?_
    filter_upwards [hA] with ω hω
    rw [Real.norm_of_nonneg (hω.1 i)]
    exact (Finset.single_le_sum (fun j _ => hω.1 j) (Finset.mem_univ i)).trans_eq hω.2
  have hb (i : ι) : MemLp (b i) 2 ρ := (ha i).comp_measurePreserving hθ
  have hu (i : ι) : AEStronglyMeasurable[U] (b i) ρ := by
    refine ⟨(hm i).mk (a i) ∘ zeroMirror,
      (hm i).stronglyMeasurable_mk.comp_measurable zeroMirror_lower,?_⟩
    exact hθ.quasiMeasurePreserving.ae_eq_comp (hm i).ae_eq_mk
  let D (v : ι × ι) (ω : Field 2) := M v.1 v.2 * (b v.2 ω * a v.1 ω)
  have hD (v : ι × ι) : Integrable (D v) ρ :=
    ((hb v.2).integrable_mul (ha v.1)).const_mul _
  have hE (v : ι × ι) : ρ[D v | zeroRecord] =ᵐ[ρ] fun ω =>
      ρ[a v.1 | zeroRecord] ω * M v.1 v.2 * ρ[a v.2 | zeroRecord] ω := by
    have he := (condExp_smul (μ := ρ) (M v.1 v.2) (b v.2 * a v.1) zeroRecord).trans
      (((zero_markov s hν hS hp hQ).factor _ _ (hu v.2) (hm v.1)
        (hb v.2) (ha v.1)).const_smul (M v.1 v.2))
    filter_upwards [he,prediction_reflect s hν hS hp hQ (ha v.2)] with ω h₁ h₂
    change ρ[D v | zeroRecord] ω =
      M v.1 v.2 * (ρ[b v.2 | zeroRecord] ω * ρ[a v.1 | zeroRecord] ω) at h₁
    rw [h₁,show ρ[b v.2 | zeroRecord] ω = _ from h₂]
    ring
  have hsum : ⇑W =ᵐ[ρ] ∑ v, D v := by
    filter_upwards [hW] with ω hω
    rw [hω,Finset.sum_apply,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [D,a,b]; ring
  refine (Projection.represents zeroRecord_le W).trans ((condExp_congr_ae hsum).trans
    ((condExp_finsetSum (fun v _ => hD v) zeroRecord).trans ?_))
  filter_upwards [ae_all_iff.mpr hE] with ω hh
  rw [Finset.sum_apply,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hh (i,j)]
    rfl

def symmetricMatrix (M : ι → ι → ℝ) (i j : ι) := (M i j + M j i)/2

omit [Fintype ι] in
theorem symmetricMatrix_comm (M : ι → ι → ℝ) (i j : ι) :
    symmetricMatrix M i j = symmetricMatrix M j i := by
  rw [symmetricMatrix,symmetricMatrix,add_comm]

omit [Fintype ι] in
theorem symmetricMatrix_bound (M : ι → ι → ℝ) (hM : ∀ i j, |M i j| ≤ 1) (i j : ι) :
    |symmetricMatrix M i j| ≤ 1 := by
  rw [symmetricMatrix,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  linarith only [(abs_add_le (M i j) (M j i)),hM i j,hM j i]

theorem symmetricMatrix_diagonal (M : ι → ι → ℝ) (a : ι → ℝ) :
    rowPair (symmetricMatrix M) a a = rowPair M a a := by
  have hswap : (∑ i, ∑ j, a i * M j i * a j) = ∑ i, ∑ j, a i * M i j * a j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold rowPair symmetricMatrix
  simp_rw [show ∀ i j, a i * ((M i j + M j i)/2) * a j =
      (2:ℝ)⁻¹ * (a i * M i j * a j + a i * M j i * a j) from fun _ _ => by ring,
    ← Finset.mul_sum,Finset.sum_add_distrib]
  rw [hswap]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
