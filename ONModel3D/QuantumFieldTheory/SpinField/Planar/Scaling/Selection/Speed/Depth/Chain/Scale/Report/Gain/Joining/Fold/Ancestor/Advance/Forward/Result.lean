module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Forward.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Forward.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Horizon.Neighbor

/-! Read the true forward block transition at the center and at every moving position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Forward

open Finset Filter PowerSeries Reference
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Jet (Fields Laws Solvers)
open Selection.Speed.Depth.Radial.Magnetic.Word.Arm (Sampling)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {N m : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {g : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}
    (b : Jet.Series g R β hc hκ hq hh D hN hs u w r₀ Y F)

open Asymptotics MeasureTheory NonGaussian
open Recovery.Layer.Band.Tree (le_combine)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Update.Ring (Step)
open Meet (PositiveScale window)
open Meet.Trajectory (Position)
open Coordinate.Center (Native)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}
    {l : Filter ℕ} {a w₀ J : ℕ → ℝ} {j : ℕ → ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hp : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in g, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)
    (ht' : ∀ᶠ s in g, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) (display hν).choose)
    (hnative : ∀ k, Native g hκ hq (fun s => R s+1) Y F k)

include b hν hp ht ht' hnative

theorem result (hj : Tendsto j l g) (ha : PositiveScale l a)
    (hr : window a =o[l] fun s => (R (j s):ℝ))
    (hS : ∀ U : ℕ, ∀ᶠ s in l, ⌈exp (U*window a s)⌉₊ ≤ S (j s)) :
    Overlap.Pushed l a j hc R F := by
  intro k B p
  have hd := (eventually_all_finset (range k)).mpr fun d _ =>
    Eventually.and (direct b hν hp ht ht' hnative hj ha hr hS (d+1) B p)
      (hj.eventually (endpoint b d))
  filter_upwards [hd,ha.pos,enough ha hr le_rfl (1:ℕ)] with s hd ha hs d hdk x hx n hn f hf
  cases d with
  | zero =>
    simp only [Overlap.following,Row.zero,_root_.zero_apply,map_zero,sub_self,abs_zero]
    exact pow_nonneg ha.le _
  | succ d =>
    have hr₀ : 1 ≤ R (j s) := (Nat.cast_le.mp hs).trans (min_le_left ..)
    obtain ⟨h₀,h₁⟩ := hd d (mem_range.mpr hdk)
    obtain ⟨hn₀,htest⟩ := h₀ x hx n hn
    have he := congrArg₂ (fun y z : ℝ => |y-z|)
      (h₁ (R (j s)) (by omega) x _ hn₀ (Overlap.pushTest hc n f))
      (h₁ (R (j s)+1) (by omega) x n ((le_combine n m).trans hn₀) f)
    exact he.trans_le (htest f hf)

theorem moving (hw : Horizon.Wide g l w₀ J a R S) (i : Position l a) :
    Overlap.Pushed l a (fun s => move (i.val s) s) hc R F :=
  result b hν hp ht ht' hnative (hw.position i) hw.active
    (hw.moving_time i) (hw.moving_space i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Forward
end
