module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Truncate.Step
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform single-step truncation of the true reverse update. Both moment orders
are selected before the growth exponent or the size of the spatial panel. -/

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


set_option maxHeartbeats 1100000 in
include b hr ht in
theorem bound (k : ℕ) :
    ∃ J a P : ℕ, 2 ≤ J ∧ ∃ c > (0:ℝ), ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i, 0 < i → i < 2*R s →
      ∀ {n M : ℕ} (hn : n ≤ M) (hM : M ≤ S s), P*(1+n) ≤ M →
      ∀ {g : Word A n → Direction} {f : Word A M → Direction} {E H : ℝ} {J' : ℕ},
      J ≤ J' → 0 < E → 0 ≤ H →
      BoundedJet (table (q s i) (positive (hq s i) hκ) (box n)) k (2*J') E g →
      BoundedJet (table (q s i) (positive (hq s i) hκ) (box M)) k J' H (f - crop hn g) →
      |coeff k (panel_read hκ hq F s x i hM f) -
        coeff k (panel_read hκ hq F s x (i+1) hM
          (nextTest hc (positive (hq s i) hκ) (fun d => layers hκ (hq s) (Y s x) d i) f))| ≤
        C*discount γ (i-R s)*(1+M)^a*(H+exp (-(c*M))*E) := by
  obtain ⟨r,a,ha,hu⟩ := common_cost b k
  obtain ⟨t,P,_,c,hc',hf⟩ := reverse_bound b hr ht k
  obtain ⟨j,e,_,_,_,_,hv⟩ := Posterior.series b hr ht k r (by omega)
  refine ⟨max r (max t j),a+e,P,ha.trans (le_max_left ..),c,hc',fun γ hγ => ?_⟩
  obtain ⟨B,hB,hu⟩ := hu (γ/2) (half_pos hγ)
  obtain ⟨C,hC,hf⟩ := hf γ hγ
  obtain ⟨V,hV,hv⟩ := hv (γ/2) (half_pos hγ)
  have hb := zero_lt_one.trans_le hB
  refine ⟨price k B C V γ,by unfold price; positivity,?_⟩
  filter_upwards [hu,hf,hv] with s hu hf hv x hx i hi hi' n M hn hM hP g f E H J' hj hE hH hg hd
  cases i with
  | zero => omega
  | succ i =>
    have hp := positive (hq s (i+1)) hκ
    have hg' := Posterior.from_jet hp (by omega) hg
    have hd' := Posterior.from_jet hp (by omega) hd
    have hl := hf x hx (i+1) hi' hn hM hP hE
      (hg'.mono le_rfl (by omega) le_rfl)
    have hnext := (hv x hx (i+1) hi' (le_refl M) hH
      (hd'.mono le_rfl (by omega) le_rfl)).1
    simp only [Nat.cast_succ] at hl hnext ⊢
    exact step (F := F) (Y := Y) (hq := hq) (hκ := hκ) (hc := hc)
      (s := s) (x := x) (i := i) (k := k) (g := g) (f := f)
      hn hM (by omega : 0 < r) hB hC hV hH hE hγ
      (hu x hx i (by omega)) (by simpa only [Nat.cast_succ] using hu x hx (i+1) hi')
      hl (hd'.mono le_rfl (by omega) le_rfl) hnext

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Truncate
end
