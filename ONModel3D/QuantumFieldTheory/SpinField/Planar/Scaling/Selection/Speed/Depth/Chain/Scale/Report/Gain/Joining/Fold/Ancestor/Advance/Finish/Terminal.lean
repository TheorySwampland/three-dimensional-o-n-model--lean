module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Finish.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Envelope
import Mathlib.Tactic.Ring

/-! Read the actual terminal panel in the chosen moment at any smaller radius.
The resulting estimate is linear in the supplied jet bound. -/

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
theorem terminal (k : ℕ) :
    ∃ r a : ℕ, 2 ≤ r ∧ ∀ γ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ {z t M : ℕ} (hM : M ≤ S s), z ≤ 1 → 0 < t → z+t ≤ R s →
      ∀ {g : Word A M → Direction} {D : ℝ},
        BoundedJet (table (q s (R s+(z+t))) (positive (hq s (R s+(z+t))) hκ) (box M)) k r D g →
        |coeff k (panel_read hκ hq F s x (R s+(z+t)) hM g)| ≤ C*(1+M)^a*exp (γ*t)*D := by
  obtain ⟨r,a,hr,h⟩ := rows b k
  refine ⟨r,a,hr,fun γ hγ => ?_⟩
  obtain ⟨C,hC,h⟩ := h γ hγ
  refine ⟨((k:ℝ)+1)*C,one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) hC,?_⟩
  filter_upwards [h] with s h x hx z t M hM hz ht hR g D hg
  have he := one_le_mul_of_one_le_of_one_le hC
    (Real.one_le_exp_iff.mpr (mul_nonneg hγ.le (Nat.cast_nonneg t)))
  have hp := positive (hq s (R s+(z+t))) hκ
  exact (read_envelope hp (by omega : 0 < r) he (h x hx hz ht hR) hM
    (Posterior.from_jet hp (by omega) hg)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Finish
end
