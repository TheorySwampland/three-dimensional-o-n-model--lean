module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Relay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Transfer
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped Topology Ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Q : FieldLaw 2} {Δ K C A : ℝ}
    {κ : Type} [Fintype κ]

private theorem linear_bound {r R : ℕ} (L : Test r →ₗ[ℝ] Test r)
    (h : ∀ X : Test r, prediction X.val r ≤ 1 → prediction (L X).val R ≤ A)
    (X : Test r) : prediction (L X).val R ≤ A * prediction X.val r := by
  have ht : Tendsto id (𝓝[>] (prediction X.val r)) (𝓝 (prediction X.val r)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (ht.const_mul A) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hx : prediction X.val r < t := ht'
  have hp := (prediction_nonneg X.val r).trans_lt hx
  have hh := h (t⁻¹ • X) (by
    rw [Submodule.coe_smul_of_tower,prediction_smul,abs_of_pos (inv_pos.mpr hp)]
    exact (inv_mul_le_iff₀ hp).mpr (by simpa only [mul_one] using hx.le))
  rw [map_smul,Submodule.coe_smul_of_tower,prediction_smul,abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp,mul_comm t] at hh
  exact hh

private theorem worst {r R : ℕ} (L : Test r →ₗ[ℝ] Test r) (A : ℝ) :
    ∃ X : Test r, prediction X.val r ≤ 1 ∧
      (prediction (L X).val R ≤ A → ∀ Y : Test r, prediction (L Y).val R ≤ A*prediction Y.val r) := by
  by_cases h : ∀ X : Test r, prediction X.val r ≤ 1 → prediction (L X).val R ≤ A
  · refine ⟨0,?_,fun _ => linear_bound L h⟩
    have hz : prediction (0 : Observable) r = 0 := by
      simpa only [zero_smul,abs_zero,zero_mul] using prediction_smul 0 0 r
    exact hz.le.trans zero_le_one
  push Not at h
  obtain ⟨X,hx,hy⟩ := h
  exact ⟨X,hx,fun ha => (hy.not_ge ha).elim⟩

/-- Once the single-mirror reading is available, the integer dilation
can be fixed before the exterior templates, the mesh, and the input.
In particular the estimate holds on the null space of the prediction. -/
theorem contract [FiniteDimensional ℝ (low Q Δ 21)]
    (s : Letter.Packet.Field.Radial.System Q Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hK : 0 < K) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∀ᶠ B : ℕ in atTop,
      ∀ (e : OrthonormalBasis κ ℝ (low Q Δ 21)) (r : ℕ → ℕ)
        (F : ∀ i, κ → Test (r i)) (G : ℕ → κ → Outer)
        (g : space Q Δ →L[ℝ] low Q Δ 21), Tendsto r atTop atTop →
        (∀ᶠ i in atTop, ∑ j, prediction (F i j).val (r i) ≤ A) →
        (∀ᶠ i in atTop, IsUnit (channel e ν (F i) (G i)) ∧
          ‖(channel e ν (F i) (G i))⁻¹ʳ‖ ≤ 2) →
        ‖g‖ ≤ 2 → (B:ℝ)^21 * ‖g - (low Q Δ 21).orthogonalProjectionOnto‖ ≤ 1 →
        Relay ν e r G g K C →
        ∀ᶠ i in atTop, ∀ X : Test (r i),
          prediction (erase e ν (F i) (G i) X).val (B*r i) ≤ ((B:ℝ)⁻¹)^20 * prediction X.val (r i) := by
  let M := 1 + (2*(2*C+1))*A
  have hM : 0 ≤ M := by unfold M; positivity
  filter_upwards [transfer (Q := Q) (Δ := Δ) (M := M) hν hK (mul_nonneg hC hM)]
    with B hB e r F G g hr hf hi hg hd h

  choose X hx hx' using fun i =>
    worst (R := B*r i) (erase e ν (F i) (G i)) (((B:ℝ)⁻¹)^20)
  let Z := fun i => erase e ν (F i) (G i) (X i)
  have hz : ∀ᶠ i in atTop, prediction (Z i).val (r i) ≤ M := by
    filter_upwards [hf,hi,h.bounded hr hg] with i hu hv hw
    exact erase_price e hu hv.2 (hx i) (hw (X i) (hx i))
  have he : ∀ᶠ i in atTop, row e ν (r i) (G i) (Z i) = 0 :=
    hi.mono fun i h' => erase_pair e ν (F i) (G i) h'.1 (X i)
  have hs : ∀ᶠ i in atTop, IsBoundedObservable (Z i).val ∧
      DependsOn (Z i).val (box (r i) : Set Site) ∧ prediction (Z i).val (r i) ≤ M :=
    hz.mono fun i hp => ⟨(Z i).property.1,(Z i).property.2,hp⟩
  exact (hB hr hs s hd (h.reflected hM hz he)).mono fun i => hx' i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall
end
