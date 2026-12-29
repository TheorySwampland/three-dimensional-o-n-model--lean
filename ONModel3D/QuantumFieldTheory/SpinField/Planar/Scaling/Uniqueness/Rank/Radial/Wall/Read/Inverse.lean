module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Projection
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual

/-! A bound on the response to each dilated finite table produces a
preimage of the physical radial vector with the prescribed norm cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Spacing}

open Stress.Insertion.Radial (flow_symm)

private theorem extend {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [AddCommGroup W] [Module ℝ W] {B : ℝ}
    (P : W →ₗ[ℝ] E) (L : W →ₗ[ℝ] ℝ)
    (hB : 0 ≤ B) (h : ∀ Y, ‖L Y‖ ≤ B * ‖P Y‖) :
    ∃ v : E, ‖v‖ ≤ B ∧ ∀ Y, ⟪v,P Y⟫_ℝ = L Y := by
  have hk : LinearMap.ker P ≤ LinearMap.ker L := by
    intro Y hY
    have hz := LinearMap.mem_ker.mp hY
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp (by simpa only [hz,norm_zero,mul_zero] using h Y))
  let g : LinearMap.range P →ₗ[ℝ] ℝ :=
    ((LinearMap.ker P).liftQ L hk).comp P.quotKerEquivRange.symm.toLinearMap
  have he (Y : W) (hp : P Y ∈ LinearMap.range P) : g ⟨P Y,hp⟩ = L Y := by
    change (LinearMap.ker P).liftQ L hk (P.quotKerEquivRange.symm ⟨P Y,hp⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image,Submodule.mkQ_apply,Submodule.liftQ_apply]
  have hb (y : LinearMap.range P) : ‖g y‖ ≤ B * ‖y‖ := by
    rcases y with ⟨z,⟨Y,rfl⟩⟩
    exact (congrArg norm (he Y (LinearMap.mem_range_self P Y))).trans_le (h Y)
  obtain ⟨φ,hφ,hφ'⟩ := exists_extension_norm_eq (LinearMap.range P) (g.mkContinuous B hb)
  refine ⟨(InnerProductSpace.toDual ℝ E).symm φ, ?_, fun Y => ?_⟩
  · rw [LinearIsometryEquiv.norm_map,hφ']
    exact g.mkContinuous_norm_le hB hb
  rw [InnerProductSpace.toDual_symm_apply]
  exact (hφ ⟨_,LinearMap.mem_range_self P Y⟩).trans (he Y _)

variable {v : Magnetic Q} {V : space Q Δ} {hm : Collision.HasProducts (normalizedLaw Q)}
    {ρ K : ℝ}

theorem Represents.inverse (h : Represents Q Δ v V hm)
    (hw : WardMoments (normalizedLaw Q))
    (hk : RepresentsCompactMoments (normalizedLaw Q) (normalizedKernel Q))
    (hg : Thermal.Dose.Leg.Geometry (normalizedKernel Q) Δ)
    (hb : Dual.Bounded Q Δ ρ K v) (hK : 0 ≤ K)
    (hs : s.val ≤ 1) :
    ∃ y : space Q Δ, ‖y‖ ≤ K * (s.val/8)^(-ρ) ∧
      flow (magneticExtension (normalizedKernel Q)) Δ s.val y = V := by
  let G := magneticExtension (normalizedKernel Q)
  let F := flow G Δ s.val
  let T := Finsupp.linearCombination ℝ (Word.vector G Δ)
  let L := (innerSL ℝ V).toLinearMap.comp T
  let P := F.toLinearMap.comp T
  have hB : 0 ≤ K * (s.val/8)^(-ρ) :=
    mul_nonneg hK (Real.rpow_nonneg (div_nonneg s.property.le (by norm_num)) _)
  have he (d : Word →₀ ℝ) : ‖L d‖ ≤ K * (s.val/8)^(-ρ) * ‖P d‖ := by
    change ‖⟪V,T d⟫_ℝ‖ ≤ _ * ‖F (T d)‖
    rw [Real.norm_eq_abs]
    have ht := h.estimate hw hk hg hb hs (fun i : d.support => i.val) (fun i => d i.val)
    simp only [value, Table.vector_ofWords] at ht
    rw [show T d = ∑ i : d.support, d i.val • Word.vector G Δ i.val by
      rw [show T d = _ from Finsupp.linearCombination_apply ℝ d,
        Finsupp.sum, ← Finset.sum_attach d.support, ← Finset.univ_eq_attach]]
    exact ht
  obtain ⟨y,hy,hy'⟩ := extend P L hB he
  refine ⟨y,hy,sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)⟩
  let z := F y - V
  obtain ⟨N,a,c,hr⟩ := image_exact hg.conformal (innerSL ℝ z) z
  change ⟪z,z⟫_ℝ = 0
  change ⟪z,∑ i, c i • Word.vector G Δ (a i)⟫_ℝ = ⟪z,z⟫_ℝ at hr
  rw [← hr, inner_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [real_inner_smul_right,inner_sub_left,flow_symm hg.conformal hg.bounded
    (show Stress.Insertion.Radial.UnitRadius s.val from ⟨s.property,hs⟩)]
  have hj := hy' (Finsupp.single (a i) 1)
  change ⟪y,F (T _)⟫_ℝ = ⟪V,T _⟫_ℝ at hj
  simp only [T,Finsupp.linearCombination_single,one_smul] at hj
  exact (congrArg (c i * ·) (sub_eq_zero.mpr hj)).trans (mul_zero _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
