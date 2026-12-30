module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Bound

/-! A finite exterior row is unchanged in the joint limit after the
short-unit correction. Test the difference before extracting the common
subsequence for the row and the reflected prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Equator.Rigid (axialUnit)
open Network.Eliminate (Label sampleMesh low pointVector realize)
open Network.Eliminate.Wall (Test Outer row channel)
open scoped Topology Ring
open Network.Eliminate.Sample
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {a : ℕ → Spacing} {Δ : ℝ}
    {u₁ v₁ u₂ v₂ R : ℝ} {κ : Type} [Fintype κ]
    {r : ℕ → ℕ} {z : ℕ → Spacing}
    {k h : ℕ → ℕ} {d K C D M q u : ℝ}
    {e : OrthonormalBasis κ ℝ (low Q Δ d)}
    {G : ℕ → κ → Outer} {g : space Q Δ →L[ℝ] low Q Δ d}
    {X : ∀ i, Test (r (k i))}
    [FiniteDimensional ℝ (low Q Δ d)] (hν : IsFreeBoundaryState betaChi ν)
    (hJ : ∀ Y : κ → Exterior →₀ ℝ, Wall.Joint ν e r
      (fun i j => outer hν (a i) Δ (Y j)) (realize e Y Q Δ).adjoint K C D q)

theorem entry (Δ : ℝ) (b : Spacing) (j : ℕ) (d : Exterior →₀ ℝ) (Z : Test j) :
    (∫ σ, (outer hν b Δ d).val σ * Z.val σ ∂ν.toMeasure) =
      ∑ v : d.support, d v.val *
        ∫ σ, (outerWord hν b Δ v.val.val).val σ * Z.val σ ∂ν.toMeasure := by
  simp only [outer_apply,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun v _ =>
    ((((outerWord hν b Δ v.val.val).property).mul Z.property.1).integrable ν).const_mul _)]
  simp only [integral_const_mul]

include hJ

theorem difference (hk : Tendsto k atTop atTop) (hM : 0 < M)
    (hx : ∀ᶠ i in atTop, prediction (X i).val (r (k i)) ≤ M)
    (hu : K < u) (hh : Tendsto (fun i => (h i : ℝ) / r (k i)) atTop (𝓝 u))
    (hz : Tendsto (fun i => (z i).val) atTop (𝓝 1)) (Y : κ → Exterior →₀ ℝ) :
    Tendsto (fun i => row e ν (r (k i))
      (fun j => outer hν (a (k i)) Δ (weighted (z (k i)) (Y j))) (X i) -
      row e ν (r (k i)) (fun j => outer hν (a (k i)) Δ (Y j)) (X i)) atTop (𝓝 0) := by
  have he (j : κ) : Tendsto (fun i =>
      (∫ σ, (outer hν (a (k i)) Δ (weighted (z (k i)) (Y j))).val σ *
        (X i).val σ ∂ν.toMeasure) -
      ∫ σ, (outer hν (a (k i)) Δ (Y j)).val σ * (X i).val σ ∂ν.toMeasure) atTop (𝓝 0) := by
    let f (v : (Y j).support) i := (weighted (z (k i)) (Y j) v.val - Y j v.val) *
      ∫ σ, (outerWord hν (a (k i)) Δ v.val.val).val σ * (X i).val σ ∂ν.toMeasure
    have hf (v : (Y j).support) : Tendsto (f v) atTop (𝓝 0) :=
      (tendsto_sub_nhds_zero_iff.mpr ((weighted_limit hz (Y j) v.val).comp hk)).op_zero_isBoundedUnder_le
        (word_bound hν hJ hk hM hx hu hh j v.val) (· * ·) (fun _ _ => (norm_mul _ _).le)
    have ht := tendsto_finsetSum Finset.univ fun v _ => hf v
    rw [Finset.sum_const_zero] at ht
    refine ht.congr fun i => ?_
    rw [entry,entry]
    simp only [f,sub_mul,Finset.sum_sub_distrib]
    rfl
  have ht := tendsto_finsetSum Finset.univ fun j _ => (he j).smul_const (e j)
  simp only [zero_smul,Finset.sum_const_zero,sub_smul,Finset.sum_sub_distrib] at ht
  simp only [Eliminate.Wall.row_apply]
  exact ht

theorem joint (hz : Tendsto (fun i => (z i).val) atTop (𝓝 1)) (Y : κ → Exterior →₀ ℝ) :
    Wall.Joint ν e r (fun i j => outer hν (a i) Δ (weighted (z i) (Y j)))
      (realize e Y Q Δ).adjoint K C D q := by
  intro k hk X M hM hx h u hu hh
  obtain ⟨l,w,hl,hw,he,hm⟩ := hJ Y k hk X M hM hx h u hu hh
  refine ⟨l,w,hl,hw,?_,hm⟩
  have ht := ((difference hν hJ hk hM hx hu hh hz Y).comp hl).add he
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short
end
