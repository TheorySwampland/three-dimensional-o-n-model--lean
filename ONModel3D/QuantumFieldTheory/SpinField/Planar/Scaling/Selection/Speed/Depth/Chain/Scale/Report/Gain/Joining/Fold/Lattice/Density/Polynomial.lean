module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Density.Panel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Charge only a fixed power of an expanding panel for every density moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Filter Asymptotics Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Chain.Scale.Report (gap)
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m N : ℕ} {K : Channel k A} {u : Letters A} {κ : ℝ} {D : Detector A X}
    {l g : Filter ℕ} {w J : ℕ → ℝ} {p z : ℕ → ℤ → Letters A}
    {F : ℕ → Row (Test.tests A) X}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {Z : ℕ → Letters A} (h : Linked l w m K u κ D p (Chain.Scale.Report.layers Z))


open Window
open Chain.Scale.Report (layers)
open Reverse (normAt)
variable [FiniteDimensional ℝ X] {ι : Type} [Fintype ι] {b : Module.Basis ι ℝ X}
    {e : Letter.Pattern A → MvPowerSeries ι ℝ} {S : ℕ → ℕ}
    {G : ∀ i, ℕ → X → Reverse.Row A (S i)}

local notation "Q" => Test.samples h.lower h.source.floor
local notation "t" => Row.base Q (Row.rows w J (measured_rows G)) (D.pull K)


open Meet.Weight (actual)

def PolynomialPanel (l : Filter ℕ) (a : ℕ → ℝ) (T : ℕ → ℕ) (z : ℕ → ℤ → Letters A)
    (W : ℤ → Reference.Expansion ℕ A X) : Prop :=
  ∀ n p : ℕ, ∃ C : ℕ, ∀ B : ℕ, ∀ᶠ s in l,
    ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → i.natAbs ≤ T s → (i+1).natAbs ≤ T s →
    ∀ N : ℕ, (N:ℝ) ≤ Real.exp (B*window a s) →
    ∀ U ⊆ box N, ∀ v : Fin (n+1) → X, (∀ j, ‖v j‖ ≤ 1) →
      (∑ x, entries (z s i) U x * |W i U x s (n+1) v / entries (z s i) U x|^p) ≤
        Real.exp ((C*(B+1):ℝ) * window a s)

set_option maxHeartbeats 1500000 in
theorem polynomialPanel (hc : Reliable g Z G)
    (ha : Ray.Aligned g (layers Z) b D e G)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hr : Compare.Response l (Weight.actual w J) t (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hx : Label.Exact l (Weight.actual w J) t R)
    (hs : J ≤ fun s => (cap S s:ℝ)) {a : ℕ → ℝ}
    (hp : PositiveScale l a) (ho : window a =O[l] fun s => (actual w J s:ℝ)) :
    PolynomialPanel l a (actual w J) (layers Z) ((Test.tests A).cylinders.words t R) := by
  intro n p
  obtain ⟨d,hd⟩ := ratePanel h hc ha hw hJ hl hr hx hs hp ho n
  obtain ⟨c,hc'⟩ := hd (Word.Density.order d p)
  refine ⟨1+(p+1)*(c+1),fun B => ?_⟩
  have ha' := hc' B
  have hc₀ : 0 ≤ ((c:ℝ)*B+1) := by positivity
  filter_upwards [ha',hp.large,Window.slow_exp hp (Taylor.slow_const hp (factor d p)) one_pos] with s hs ht hf i hi hj hk N hN U hU v hv
  have hq := positive (h.source.floor s i) h.lower
  have he := estimate hq (hs i hi hj hk N hN) hU v hv
  refine (Word.Density.all_moments he (fun x => (hq U x).le) (total _ _)
    (Real.exp_pos _).le (Real.exp_pos _).le).trans ?_
  have hC := Real.one_le_exp_iff.mpr (mul_nonneg hc₀ (zero_le_one.trans ht))
  refine (polynomial d p hC).trans ((mul_le_mul_of_nonneg_right hf (by positivity)).trans ?_)
  rw [← Real.exp_natCast_mul,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  rw [← mul_assoc, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans ht)
  have h₁ : (c:ℝ)*B+1 ≤ (c+1:ℝ)*(B+1:ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) c,Nat.cast_nonneg (α := ℝ) B]
  rw [add_mul 1 _ ((B:ℝ)+1),one_mul,mul_assoc ((p:ℝ)+1) ((c:ℝ)+1)]
  exact add_le_add (by simp) (mul_le_mul_of_nonneg_left h₁ (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
