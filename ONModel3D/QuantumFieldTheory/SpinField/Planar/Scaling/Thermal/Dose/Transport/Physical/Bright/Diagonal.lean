module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Algebra

/-! A bounded diagonal table is a linear combination of four nonnegative
tables on the same region. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright

open Equator.Loop.Time.Light Equator.Contact.Outer.Multiply
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config)
open Equator.Loop.Time.Light.Plane (nested nested_le realize Hilbert)
open Equator.Loop.Time.Light.Recover (pullback pullback_inner)
open MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

open Matrix (diagonal)
open Rows (varying)
local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Ultrafilter Index} {j : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer}
    {M : VonNeumannAlgebra H} {F : ℕ → Finset Bit}

private theorem pullback_linear {X Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}
    (a b : ℂ) (hx : pullback j X ∈ M) (hy : pullback j Y ∈ M) :
    pullback j (a • X + b • Y) ∈ M := by
  have he : pullback j (a • X + b • Y) = a • pullback j X + b • pullback j Y := by
    ext x
    simp [pullback]
  rw [he]
  exact M.add_mem (M.toStarSubalgebra.smul_mem hx a) (M.toStarSubalgebra.smul_mem hy b)

variable (hf : ∀ᶠ p in V, F p.1 ⊆ Patch.total p)
    (h : ∀ A : Rows.Table (fun p => F p.1), (∀ p x y, 0 ≤ A.matrix p x y) → pullback j (A.read V) ∈ M)

include hf h

private theorem varying_mem (f : ∀ p : Index, Pattern (F p.1) → ℝ) (hb : ∀ p w, |f p w| ≤ 1) :
    pullback j ((varying F f hb).read V) ∈ M := by
  let g (p : Index) (x) := max (f p x) 0
  let m (p : Index) (x) := max (-f p x) 0
  have hg (p : Index) (x) : |g p x| ≤ 1 := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_trans (le_abs_self _) (hb _ _)) zero_le_one
  have hm (p : Index) (x) : |m p x| ≤ 1 := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_trans (neg_le_abs _) (hb _ _)) zero_le_one
  have he : (varying F f hb).read V =
      (1:ℂ) • (varying F g hg).read V + (-1:ℂ) • (varying F m hm).read V := by
    refine Rows.Table.read_linear hf _ _ fun p => ?_
    simp only [varying,← Matrix.diagonal_smul,Matrix.diagonal_add]
    congr 1
    funext x
    simp only [Pi.smul_apply,one_smul,neg_one_smul,← sub_eq_add_neg,← Complex.ofReal_sub]
    exact congrArg Complex.ofReal (max_zero_sub_max_neg_zero_eq_self (f p x)).symm
  rw [he]
  refine pullback_linear _ _ (h _ fun p x y => ?_) (h _ fun p x y => ?_)
  all_goals
    simp only [varying,Matrix.diagonal_apply]
    split
    · exact Complex.zero_le_real.mpr (le_max_right _ _)
    exact le_rfl

theorem diagonal_mem (A : Rows.Table (fun p => F p.1)) {f : ∀ p : Index, Pattern (F p.1) → ℂ}
    (ha : ∀ p, A.matrix p = diagonal (f p)) : pullback j (A.read V) ∈ M := by
  obtain ⟨C,hC,hf'⟩ := A.diagonal_bound ha
  have bound {x : ℝ} (hx : |x| ≤ C) : |C⁻¹ * x| ≤ 1 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hC),inv_mul_le_iff₀ hC,mul_one]
    exact hx
  have hr (p : Index) (w) := bound ((Complex.abs_re_le_norm (f p w)).trans (hf' p w))
  have hi (p : Index) (w) := bound ((Complex.abs_im_le_norm (f p w)).trans (hf' p w))
  rw [A.read_parts hf ha hC hr hi]
  exact pullback_linear _ _ (varying_mem hf h _ hr) (varying_mem hf h _ hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright
end
