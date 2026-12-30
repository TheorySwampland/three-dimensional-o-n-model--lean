module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Hidden
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Hidden
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Response

/-! Read all selected point rows and a bound for the mirror on one
subsequence. The allowance in the mirror may include a hidden term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Uniqueness.Rank.Radial.Wall.Read (space)
open Network.Eliminate (low step)
open Network.Eliminate.Wall (Test Outer row)
open scoped Topology Ring
open Network.Eliminate (realize pointVector)
open Network.Eliminate.Sample (Exterior outer outerWord)
open Uniqueness.Rank.Radial.Projection (combine)
open scoped RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {a : ℕ → Spacing} {r : ℕ → ℕ} {U : Ultrafilter ℕ}
    {κ : Type} [Fintype κ] {Δ p : ℝ} [FiniteDimensional ℝ (low Q Δ p)]

theorem point_row (hν : IsFreeBoundaryState betaChi ν)
    (e : OrthonormalBasis κ ℝ (low Q Δ p)) (d : κ → Exterior →₀ ℝ)
    (X : ∀ i, Test (r i)) (w : space Q Δ) (hU : (U : Filter ℕ) ≤ atTop)
    (ht : ∀ v : Exterior, Tendsto (fun i => ∫ σ, (outerWord hν (a i) Δ v.val).val σ *
      (X i).val σ ∂ν.toMeasure) (U : Filter ℕ) (𝓝 ⟪pointVector Q Δ v,w⟫))
    {m : ℕ → ℝ} {A : ℝ} (hm : ∀ ε > (0:ℝ), ∀ᶠ i in (U : Filter ℕ), m i ≤ A + ε) :
    ∃ l : ℕ → ℕ, Tendsto l atTop atTop ∧
      Tendsto (fun i => row e ν (r (l i)) (fun j => outer hν (a (l i)) Δ (d j)) (X (l i)))
        atTop (𝓝 ((realize e d Q Δ).adjoint w)) ∧
      ∀ ε > (0:ℝ), ∀ᶠ i in atTop, m (l i) ≤ A + ε := by
  classical
  let S := Finset.univ.biUnion fun i => (d i).support
  let f (i : ℕ) (v : S) := ∫ σ, (outerWord hν (a i) Δ v.val.val).val σ * (X i).val σ ∂ν.toMeasure
  have hf : Tendsto f (U : Filter ℕ) (𝓝 (fun v : S => ⟪pointVector Q Δ v.val,w⟫)) :=
    tendsto_pi_nhds.mpr fun v => ht v.val
  obtain ⟨l,hl,he,hm'⟩ := Height.extract hU hf hm
  refine ⟨l,hl,?_,hm'⟩
  have hs (i : κ) : ∀ v ∈ (d i).support, v ∈ S :=
    fun _ hv => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hv⟩
  let T := (realize e d Q Δ).adjoint
  have hT (i : κ) : ⟪e i,T w⟫ = ⟪combine (pointVector Q Δ) (d i),w⟫ := by
    have hy : realize e d Q Δ (e i) = combine (pointVector Q Δ) (d i) := by
      rw [Eliminate.realize_apply]
      simp only [e.inner_eq_ite,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true]
    unfold T
    rw [ContinuousLinearMap.adjoint_inner_right,hy]
  have hsum := tendsto_finsetSum (Finset.univ : Finset κ) fun i _ =>
    (Eliminate.Sample.outer_limit hν (a := a ∘ l) (r := r ∘ l) (d i) (fun n => X (l n)) w
      (fun v hv => tendsto_pi_nhds.mp he ⟨v,hs i v hv⟩)).smul_const (e i)
  simp_rw [← hT] at hsum
  rw [e.sum_repr'] at hsum
  simp only [Eliminate.Wall.row_apply]
  exact hsum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall
end
