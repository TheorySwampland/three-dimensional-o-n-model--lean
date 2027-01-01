module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Truncate.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Recurs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use one trajectory and one pair of moment bounds throughout an interval starting
at the physical center. The error is uniform in every step of this interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Truncate

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Green (discount discount_pos)
open Meet.Reading (positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Jet (Fields Laws Solvers input point)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical Topology
open Update.Ring (Step)
open Recovery.Letter (Word)
open WordJet (Direction)
open PowerSeries (coeff)
open Jet (layers)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Meet.Taylor (table kernel)
open Recovery.Layer.Band.Tree (combine le_combine)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior (crop)

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w₀ : Solvers q S X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ε : ℝ}

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)


def reading (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (F : Laws A X S)
    (R : ℕ → ℕ) (s : ℕ) (x : X) (k : ℕ) {M : ℕ} (hM : M ≤ S s)
    (G : ℕ → Word A M → Direction) (i : ℕ) :=
  coeff k (panel_read hκ hq F s x (R s + i) hM (G i))

set_option maxHeartbeats 950000 in
include b hr ht in
theorem segment (k : ℕ) :
    ∃ J a P : ℕ, 2 ≤ J ∧ ∃ c > (0:ℝ), ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ {t M L J' : ℕ} (hM : M ≤ S s), t ≤ R s →
      P*(1+M/L) ≤ M → J ≤ J' →
      ∀ {G : ℕ → Word A M → Direction} {E H : ℝ}, 0 < E → 0 ≤ H →
      Spatial.Evolves hc hκ hq Y F s x (R s) t G →
      (∀ i ≤ t, ∃ g : Word A (M/L) → Direction,
        BoundedJet (table (q s (R s+i)) (positive (hq s (R s+i)) hκ) (box (M/L))) k (2*J') E g ∧
        BoundedJet (table (q s (R s+i)) (positive (hq s (R s+i)) hκ) (box M)) k J' H
          (G i - crop (Nat.div_le_self M L) g)) →
      ∀ i < t, |reading hκ hq F R s x k hM G (i+1) - reading hκ hq F R s x k hM G i| ≤
        C*exp (γ*t)*(1+M)^a*(H+exp (-(c*M))*E) := by
  obtain ⟨J,a,P,hJ,c,hc',h⟩ := bound b hr ht k
  refine ⟨J,a,P,hJ,c,hc',fun γ hγ => ?_⟩
  obtain ⟨C,hC,h⟩ := h γ hγ
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with s h x hx t M L J' hM ht' hP hj G E H hE hH hG hloc i hi
  obtain ⟨g,hg,hd⟩ := hloc i hi.le
  have hh := h x hx (R s+i) (by omega) (by omega) (Nat.div_le_self _ _) hM hP hj hE hH hg hd
  unfold reading
  rw [abs_sub_comm,← Nat.add_assoc,hG i hi]
  refine hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ hC.le) (by positivity)) (by positivity))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hγ.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Truncate
end
