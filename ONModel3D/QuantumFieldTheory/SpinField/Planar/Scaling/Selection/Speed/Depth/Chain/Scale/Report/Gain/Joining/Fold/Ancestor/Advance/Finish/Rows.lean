module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Common

/-! The terminal row at positive distance from the center uses the preceding
equation. Its growth depends only on that distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Finish

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Green (discount discount_pos)
open Meet.Reading (positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Jet (Fields Laws Solvers input point)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical Topology
open Recovery.Letter (Word)
open WordJet (Direction)
open PowerSeries (coeff)
open Jet (layers)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Meet.Taylor (table kernel)
open Recovery.Layer.Band.Tree (combine le_combine)

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w₀ : Solvers q S X}

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)

include b in
theorem rows (k : ℕ) :
    ∃ r a : ℕ, 2 ≤ r ∧ ∀ γ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ {z t : ℕ}, z ≤ 1 → 0 < t → z+t ≤ R s →
      ∀ j < k, Reverse.Cost (q s (R s+(z+t))) r a (C*exp (γ*t)) (F s x j (R s+(z+t))) := by
  obtain ⟨r,a,hr,h⟩ := common_cost b k
  refine ⟨r,a,hr,fun γ hγ => ?_⟩
  obtain ⟨C,hC,h⟩ := h γ hγ
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with s h x hx z t hz ht hR j hj
  have hi : R s + (z+t) - 1 < 2*R s := by omega
  have hh := h x hx _ hi j hj
  rw [Nat.sub_add_cancel (by omega : 1 ≤ R s+(z+t))] at hh
  have hm : (((R s + (z+t) - 1 : ℕ) : ℤ) - R s).natAbs ≤ t := by omega
  exact hh.mono (mul_nonneg (zero_le_one.trans hC) (discount_pos ..).le)
    le_rfl le_rfl (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hγ.le))
      (zero_le_one.trans hC))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Finish
end
