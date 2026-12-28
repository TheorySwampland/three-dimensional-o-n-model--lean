module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit.Composition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Recursion

/-! A single detected row determines all two-sided nonlinear coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit

open Filter Meet Meet.Trajectory Meet.Green Meet.Resolvent
open scoped Topology

variable {ι H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {k : ℕ}

variable {L R : H →L[ℝ] G} {P D : H →L[ℝ] X} {ρ K : ℝ} {M : Mode L R P ρ K}
    {z w : ℤ → H}

variable {p q : ℤ → FormalMultilinearSeries ℝ X H}
    {Q : FormalMultilinearSeries ℝ (H × H) G}

/-- A two-sided solution of the stationary nonlinear pencil, with a
subexponential estimate for each degree separately. -/
structure Solves (L R : H →L[ℝ] G) (Q : FormalMultilinearSeries ℝ (H × H) G)
    (p : ℤ → FormalMultilinearSeries ℝ X H) : Prop where
  growth : Growth (pure ()) (fun _ => p)
  equation : ∀ i k v, R (p (i+1) k v) - L (p i k v) = Q.comp (pair p i) k v

theorem Solves.column (h : Solves L R Q p) (v : Fin k → X) :
    Mild (pure ()) (fun _ i => p i k v) :=
  ((h.growth k).norm.mul (Mild.const (pure ()) (∏ j, ‖v j‖))).mono
    (Eventually.of_forall fun _ i => (p i k).le_opNorm v)

theorem Solves.unique (hp : Solves L R Q p) (hq : Solves L R Q q)
    (hm : Right M) (hD : ∀ x, D (M.anchor x) = x)
    (hρ : 0 < ρ) (hK : 0 ≤ K) (h₁ : Q 1 = 0)
    (hc : D.compFormalMultilinearSeries (p 0) = D.compFormalMultilinearSeries (q 0)) :
    p = q := by
  suffices ∀ k i, p i k = q i k from funext fun i => funext fun k => this k i
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i
    apply ContinuousMultilinearMap.ext
    intro v
    refine congrFun (determined hm hD hρ hK (hp.column v) (hq.column v) ?_ ?_) i
    · exact DFunLike.congr_fun (congrFun hc k) v
    intro j
    rw [hp.equation,hq.equation]
    have he : Q.comp (pair p j) k = Q.comp (pair q j) k := by
      apply Green.triangular h₁
      intro d hd
      simp only [pair,ih d hd]
    rw [he]

theorem Solves.shift (hp : Solves L R Q p) :
    Solves L R Q (fun i => p (i+1)) :=
  ⟨fun k => (hp.growth k).next,fun i => hp.equation (i+1)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit
end
