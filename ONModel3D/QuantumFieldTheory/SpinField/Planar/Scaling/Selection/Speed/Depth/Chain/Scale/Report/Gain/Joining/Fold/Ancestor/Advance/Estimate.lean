module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Leakage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Series.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use true sensors and the forward expansion for every subbox on the same time segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos discount_one)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Selection.Speed.Depth.Radial.Magnetic.Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w₀ w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

variable (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)

open Marginal.Series (scale scale_pos)
open Update.Ring (Step)
open Meet.Taylor (table)

variable (hν : IsFreeBoundaryState betaChi ν)
    (he : η ≤ (Exterior.ring hν).choose)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)

include b hν he ht in
theorem Leakage.actual (k r : ℕ) (hr : 0 < r) :
    ∃ c > (0:ℝ), ∃ a : ℕ, ∀ γ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ {z t i : ℕ}, z ≤ 1 → z+t ≤ R s → i < t → ∀ M,
        Leakage (positive (hq s (R s+z+i)) hκ)
          (fun j => layers hκ (hq s) (Y s x) j (R s+z+i)) k r m M
          (C*(1+(M:ℝ))^a*exp (γ*t)) c := by
  obtain ⟨δ,hδ,K,hK,h⟩ := (Exterior.ring hν).choose_spec.2
  obtain ⟨d,hd,hu⟩ := Marginal.Series.forward b k (max 2 (Exterior.order k r)) (le_max_left ..)
  obtain ⟨P,hP,a,c,hc',hv⟩ := Exterior.full h hK.le hδ k r hr hd
  refine ⟨c,hc',a,fun γ hγ => ?_⟩
  obtain ⟨D₀,hD,hu⟩ := hu (scale γ a) (scale_pos hγ a)
  have hD' := zero_lt_one.trans_le hD
  have hP' := zero_lt_one.trans_le hP
  refine ⟨local_price P D₀ γ m a,le_add_of_nonneg_right (by positivity),?_⟩
  filter_upwards [ht,hu] with s hs' hu x hx z t i hz hR hi M
  have h' : R s+z+i < 2*R s := by omega
  obtain ⟨L,V,O,κ₁,ε,hε,hV,_⟩ := (hs' _ h').reported
  have hm := one_le_mul_of_one_le_of_one_le hD
    (discount_one (scale_pos hγ a).le (((R s+z+i:ℕ):ℤ)-R s))
  intro n U hU hn hM B hB f hf hl
  have h₁ := hv hV (hε.trans he) hU hn hM (hh s _) hm hB
    (G := fun j => layers hκ (hq s) (Y s x) j (R s+z+i))
    (fun j hj => (hu x hx _ h'.le j hj).mono (le_max_right ..) le_rfl le_rfl) hf hl
  exact h₁.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (leak_scale hP hD hγ M m a (R s) hz hi.le) hB.le) (Real.exp_pos _).le)


end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
