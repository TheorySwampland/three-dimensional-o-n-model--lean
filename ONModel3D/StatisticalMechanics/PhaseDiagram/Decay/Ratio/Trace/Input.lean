module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Record

/-! The statements of other pages used by arrival/hilbert.md. `Seam` is the
decomposition of plateau/seamfield.md with the signs of traceaxis/pole.md (2),
`Spread` is plateau/spread.md (2), `Maximal` the second estimate of
summable/collar.md (5), and `Near` the step (2) of arrival/hilbert.md, which that
page derives from arrival/front.md, reconnect/turn.md and continuity/prediction.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace

open MvPolynomial Filter MeasureTheory
open Duration (Window window two)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+}

/-- Words of a given net charge in the letters of a set of sites. -/
structure Graded (S : Set Site) (c : ℤ) (W : Word) : Prop where
  charge : IsWeightedHomogeneous (fun l : Site × Bool => if l.2 then (-1 : ℤ) else 1) W c
  support : W ∈ supported ℝ {l : Site × Bool | l.1 ∈ S}

/-- The height of the plane at distance `m / 2` from the origin on one of the two sides. -/
def height (up : Bool) (m : ℤ) : ℤ := if up then -m else m

/-- The sites on the side of the origin of that plane. -/
def side (k : Fin 3) (up : Bool) (m : ℤ) : Set Site :=
  if up then {x | -m ≤ 2 * x k} else {x | 2 * x k ≤ m}

/-- The reflected square of the observable of a word. -/
def reflected (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (k : Fin 3)
    (h : ℤ) (F G : Word) : ℝ :=
  ∫ σ, (observe i j σ F * conj (observe i j (σ ∘ (Normal.axis k).mirror h) G)).re ∂ν.toMeasure

/-- The seams of growing tori along one plane of a state. The `L`-th measure is the law,
weighted by the couplings of the seam, of the table of one-sided integrals. Its records
of net charge one are positive and satisfy the signs of the third order. The integral of
two tables converges to the reflected pairing of the state. -/
structure IsSeam (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (k : Fin 3)
    (up : Bool) (m : ℤ) (ω : ℕ → Measure Table) : Prop where
  record : ∀ r : ℕ, ∀ᶠ L in atTop, ∀ᵐ A ∂ω L, IsNet (side k up m ∩ box r) A ∨
    ∀ W, Graded (side k up m ∩ box r) 1 W → read A W = 0
  square : ∀ W, Graded (side k up m) 1 W → ∀ᶠ L in atTop, MemLp (fun A => read A W) 2 (ω L)
  glue : ∀ F G, Graded (side k up m) 1 F → Graded (side k up m) 1 G →
    Tendsto (fun L => ∫ A, read A F * read A G ∂ω L) atTop
      (𝓝 (reflected i j ν k (height up m) F G))

/-- Every half-integer coordinate plane has seams, plateau/seamfield.md (1). -/
def Seam (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (k : Fin 3) (up : Bool) (m : ℤ), Odd m → ∃ ω, IsSeam i j ν k up m ω

/-- The mean of an observable over the translates by a probability. -/
def spread (μ : Window) (U : SpinConfiguration N → ℂ) (σ : SpinConfiguration N) : ℂ :=
  μ.sum fun a t => (t : ℂ) * U fun x => σ (x + a)

/-- One probability on translations keeps the reflected square of every observable of the
box of radius `D / 2` up to a constant, plateau/spread.md (2). The plane moves inward by half a
step, from the distance `D` to `D - 1 / 2`. -/
def Spread (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ κ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ D r : ℕ, 1 ≤ r → 8 * r ≤ D → D ≤ κ * r → ∀ (k : Fin 3) (up : Bool),
    ∃ μ : Window, IsSource μ r ∧ (∀ x, μ x ≤ C / (D : ℝ) ^ 3) ∧
      ∀ U : SpinConfiguration N → ℂ, Continuous U → DependsOn U (box (D / 2) : Set Site) →
        echo ν U (.axis k) (height up (2 * D)) ≤
          C * echo ν (spread μ U) (.axis k) (height up (2 * D - 1))

/-- The maximum of the one-sided integrals over the translates of a whole word,
summable/collar.md (5), with the nearer plane at distance `D / 2`. -/
def Maximal (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ κ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ D r : ℕ, 1 ≤ r → 16 * r ≤ D → D ≤ κ * r → ∀ (k : Fin 3) (up : Bool)
    (ω : ℕ → Measure Table), IsSeam i j ν k up (2 * D - 1) ω → ∀ W, Graded (box (D / 4)) 1 W →
      ∀ η : ℝ, 0 < η → ∀ᶠ L in atTop,
        ∫ A, (⨆ x : box r, |read A (move x W)|) ^ 2 ∂ω L ≤
          C * reflected i j ν k (height up D) W W + η

/-- The windows of the page: total mass at most `K b` on the box of radius `b`, and a
bounded two-point function with the source. -/
structure IsWindow (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (p : Window)
    (b : ℕ) (K : ℝ) (d : Window) : Prop where
  support : d.support ⊆ box b
  mass : d.sum (fun _ a => |a|) ≤ K * b
  response : two i j ν p (d.mapRange (fun a => |a|) abs_zero) ≤ K

/-- A centred neutral word times one ordinary window has a small reflected square,
arrival/hilbert.md (2). -/
def Near (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ K : ℝ, ∃ (κ : ℕ) (C α : ℝ), 1 ≤ κ ∧ 0 ≤ C ∧ 0 < α ∧ ∀ (p : Window) (b D : ℕ)
    (d : ℕ → Window) (q : Window), 1 ≤ b → IsSource p b → C * b ≤ D →
    (∀ t < 2, IsWindow i j ν p b K (d t)) → 0 ≤ q → (∀ x, √(D : ℝ) ^ 5 * q x ≤ 1) →
    q.support ⊆ box (D / κ) → ∀ (k : Fin 3) (up : Bool),
      let H := single p d (fun t => two i j ν p (d t)) 0 * leg q
      let J := double p d (fun t => two i j ν p (d t)) (fun t u => defect i j ν p (d t) (d u)) 0 1 *
        leg q
      reflected i j ν k (height up D) H H ≤ C * ((b : ℝ) / D) ^ α ∧
        reflected i j ν k (height up D) J J ≤ C * ((b : ℝ) / D) ^ α

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace
end
