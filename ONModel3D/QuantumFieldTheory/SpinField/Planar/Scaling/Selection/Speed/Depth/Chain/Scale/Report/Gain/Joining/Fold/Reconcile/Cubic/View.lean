module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Ordinary

/-! The largest retained depth can be used for both readings since the
expense of a rotated tone is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Filter Finset Network WordJet PowerSeries Real
open Network.Flow.Mark (Book)
open Network.Flow.Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Weight (start)
open scoped Classical

variable {κ X : Type} [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup X] {F : Flow.Frame κ} {b : Book κ}
    {g : Filter ℕ} {A : ℕ → ℝ} {T : ℕ → ℕ}
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}

def View (g : Filter ℕ) (F : Flow.Frame κ) (b : Book κ) (A : ℕ → ℝ) (T : ℕ → ℕ)
    (p : ℕ → ℕ → List Signal.Mark → X → Direction) : Prop :=
  ∀ L k : ℕ, ∃ D ≥ (1:ℝ), ∃ c > (0:ℝ), ∃ d : ℕ, ∀ᶠ s in g,
    ∀ t : F.Tone, F.size t ≤ A s → t.val.val.1 ≤ L →
    ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (T s), d ≤ j →
    ∀ x : X, ‖x‖ ≤ 1 → ∀ a : Group3,
      testNorm k 1 (Short.read b.unit b.base b.left b.right p s j t x -
        C (polarity a.2 t.val.val) * Short.read b.unit b.base b.left b.right p s j (tone a t) x)
      ≤ exp (-c*j)

theorem View.last (h : View g F b A T p) (ht : Tendsto T g atTop) (L k : ℕ) :
    ∃ D ≥ (1:ℝ), ∃ c > (0:ℝ), ∀ᶠ s in g,
      ∀ t : F.Tone, F.size t ≤ A s → t.val.val.1 ≤ L →
      Meet.Weight.start D (F.size t) ≤ T s → ∀ x : X, ‖x‖ ≤ 1 → ∀ a : Group3,
      testNorm k 1 (Short.read b.unit b.base b.left b.right p s (T s) t x -
        C (polarity a.2 t.val.val) * Short.read b.unit b.base b.left b.right p s (T s) (tone a t) x)
      ≤ exp (-c*T s) := by
  obtain ⟨D,hD,c,hc,d,he⟩ := h L k
  refine ⟨D,hD,c,hc,?_⟩
  filter_upwards [he,ht.eventually_ge_atTop d] with s hs hd t hA hL hj
  exact hs t hA hL _ (mem_Icc.mpr ⟨hj,le_rfl⟩) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
