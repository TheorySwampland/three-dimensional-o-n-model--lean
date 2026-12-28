module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Countable tests for a pair of windows. The closed condition
quantifies over all the positive and negative bumps simultaneously.
There is no choice of lattice realization in these tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Recurrence

open Critical Filter Collision TopologicalSpace QFTInfra.Foundation
open FirstZero.Return (Tail)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

abbrev Index := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def window (F : Tail → FieldLaw 2) (k : ℕ) (x y : Point 2) (r : ℝ) (b : ℂ) (ε : ℝ) :
    Set Tail :=
  ⋂ f : Fin k → RealTest, ⋂ g : Fin k → RealTest, ⋂ _ : ∀ i, IsUnitBumpAt (f i) x r,
    ⋂ _ : ∀ i, IsUnitBumpAt (g i) y r,
    {U | dist (moment (normalized (F U)) (List.ofFn f) (List.ofFn g)) b ≤ ε}

theorem mem_window {F : Tail → FieldLaw 2} {k : ℕ} {x y : Point 2} {r ε : ℝ} {b : ℂ}
    {U : Tail} : U ∈ window F k x y r b ε ↔
    ∀ f g : Fin k → RealTest, (∀ i, IsUnitBumpAt (f i) x r) → (∀ i, IsUnitBumpAt (g i) y r) →
      dist (moment (normalized (F U)) (List.ofFn f) (List.ofFn g)) b ≤ ε := by
  simp only [window, Set.mem_iInter, Set.mem_ofPred_eq]

def selected (F : Tail → FieldLaw 2) : Index → Set Tail
  | (k, i, j, n, l, m) =>
    window F k (denseSeq (Point 2) i) (denseSeq (Point 2) j) (Rotation.radius n)
      (denseSeq ℂ l) (Rotation.radius m)

def test (F : Tail → FieldLaw 2) (i : Index) : Tail → ℝ :=
  (selected F i).indicator (fun _ => 1)

variable {D c : ℝ} {s : Schedule D} {F : Tail → FieldLaw 2}

theorem continuous_word (h : Family s F) (hc : 0 < c) (hd : Density D c)
    (f g : List RealTest) : Continuous (fun U => moment (normalized (F U)) f g) := by
  refine continuous_iff_continuousAt.mpr fun U => ?_
  exact tendsto_moment (h.tendsto_normalized hc hd (tendsto_id (x := 𝓝 U))) f g

theorem measurable_test (h : Family s F) (hc : 0 < c) (hd : Density D c) (i : Index) :
    @Measurable Tail ℝ (borel Tail) _ (test F i) := by
  let : MeasurableSpace Tail := borel Tail
  let : BorelSpace Tail := ⟨rfl⟩
  have hcl : IsClosed (selected F i) := by
    obtain ⟨k, a, b, n, l, m⟩ := i
    unfold selected window
    refine isClosed_iInter fun f => isClosed_iInter fun g =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact isClosed_le ((continuous_word h hc hd _ _).dist continuous_const) continuous_const
  exact measurable_const.indicator hcl.measurableSet

theorem eventually_mem {U : Tail} {V : ℕ → Tail} {L : Filter ℕ}
    (hv : ∀ i, Tendsto (test F i ∘ V) L (𝓝 (test F i U))) (i : Index)
    (hi : U ∈ selected F i) : ∀ᶠ n in L, V n ∈ selected F i := by
  have hp : 0 < test F i U := by rw [test, Set.indicator_of_mem hi]; exact zero_lt_one
  filter_upwards [(hv i).eventually_const_lt hp] with n hn
  by_contra hh
  simp only [Function.comp_apply, test, Set.indicator_of_notMem hh, lt_self_iff_false] at hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Recurrence
end
