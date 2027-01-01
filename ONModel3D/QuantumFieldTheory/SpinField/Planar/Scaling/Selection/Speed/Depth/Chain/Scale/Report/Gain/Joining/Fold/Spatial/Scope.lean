module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Bill

/-! The one-step and the accumulated estimates use the same time-dependent rules.
A block may start at any admissible time and end anywhere in the horizon. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Finset Reference Real
open Reverse (Test normAt lift normAt_mono normAt_lift normAt_nonneg)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {n m N r R k j a P : ℕ} {p q : Letters A}
    {B C D E H c : ℝ} {f g : Test A N}

open Filter

variable {X : Type} [NormedAddCommGroup X]
    {l : Filter ℕ} {T : ℕ → ℕ} {u : ℕ → ℕ → Letters A} {W : ℕ → X → ℕ → ℕ → Rule A}
    {G : ℕ → ℕ → Test A N} {d t z L : ℕ} {γ : ℝ}

def Starts (p : Letters A) (G : ℕ → ℕ → Test A N) (hn : n ≤ N) (k r : ℕ) (D : ℝ) :=
  ∀ d < k, normAt p r (G 0 d) ≤ D ∧ ∃ g, G 0 d = lift hn g

theorem Starts.mono {hn : n ≤ N} (h : Starts p G hn k r D) (hd : d ≤ k) (hj : j ≤ r) :
    Starts p G hn d j D := fun i hi =>
  ⟨(normAt_mono _ hj _).trans (h i (hi.trans_le hd)).1,(h i (hi.trans_le hd)).2⟩

theorem Starts.first {hn : n ≤ N} (h : Starts p G hn k r D) (hd : d < k)
    (hj : 2*j ≤ r) (hD : D ≤ H) (hm : m ≤ N) (h' : n ≤ m) :
    Approx p hm (2*j) j H 0 (G 0 d) := by
  obtain ⟨hu,g,hg⟩ := h d hd
  rw [hg] at hu ⊢
  exact (Approx.start hn g ((normAt_mono _ hj _).trans (hu.trans hD)) le_rfl).enlarge hm h'

structure Rates (p q : Letters A) (U : ℕ → Rule A) (hn : n ≤ m) (hm : m ≤ N)
    (k R r : ℕ) (B E : ℝ) : Prop where
  diagonal : Move (U 0) p q (le_refl m) hm (2*r) r (2*r) r 1 (B*E)
  other : ∀ d ≤ k, Move (U d) p q hn hm R R (2*r) r B (B*E)

def Regular (l : Filter ℕ) (T : ℕ → ℕ) (u : ℕ → ℕ → Letters A)
    (W : ℕ → X → ℕ → ℕ → Rule A) : Prop :=
  ∀ k r : ℕ, 2 ≤ r → ∃ R a P : ℕ, 2 ≤ R ∧ ∃ c > (0:ℝ),
    ∀ γ > (0:ℝ), ∃ B ≥ (1:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*T s,
    ∀ {n m N : ℕ} (hn : n ≤ m) (hm : m ≤ N), 4 ≤ m → P*(1+n) ≤ m →
      Rates (u s i) (u s (i+1)) (W s x i) hn hm k R r (bill B a γ (T s) N) (exp (-(c*m)))

def Localized (l : Filter ℕ) (T : ℕ → ℕ) (u : ℕ → ℕ → Letters A)
    (W : ℕ → X → ℕ → ℕ → Rule A) (k : ℕ) : Prop :=
  ∀ r L : ℕ, 2 ≤ r → 0 < L → ∃ J a P : ℕ, 2 ≤ J ∧ ∃ c > (0:ℝ),
    ∀ γ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
    ∀ {z t N n : ℕ} (hn : n ≤ N), z+t ≤ 2*T s → t ≤ N → P*(1+n) ≤ N →
    ∀ {G : ℕ → ℕ → Test A N} {D : ℝ}, 0 ≤ D → Starts (u s z) G hn k J D →
      Recurs G (fun i => W s x (z+i)) t →
      Prefix (fun i => u s (z+i)) G (Nat.div_le_self N L) t k r
        (bill C a γ (T s) N * D) (exp (-(c*N)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
