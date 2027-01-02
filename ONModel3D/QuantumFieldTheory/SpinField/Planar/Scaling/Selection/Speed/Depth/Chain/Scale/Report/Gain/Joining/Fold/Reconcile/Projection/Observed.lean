module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.View
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All orders through the requested one share one estimate on the
observed table. Only the number of endpoint items is fixed, while the
number of intervening marks is unrestricted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Network Finset WordJet PowerSeries Real
open Meet (PositiveScale)
open Meet.Weight (threshold actual start start_mono Room)
open Network.Flow.Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Selection.Path.Series (Family)
open scoped Classical Topology

variable {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {g : Filter ℕ} {w J A : ℕ → ℝ} {N : ℕ → ℕ} {F : Flow.Frame κ}
    {u : Flow.Wide} {G : Arm.Rate} {K H : ℝ} {z : ℕ → Table.Map F.Tone}
    {r : ℕ → F.Tone → ℝ} {p : ℕ → ℕ → F.Tone → X → Direction}

def deviation (a : Group3) (t : F.Tone) : Table.Map F.Tone →L[ℝ] ℝ :=
  Table.eval t - polarity a.2 t.val.val • Table.eval (Cubic.tone a t)

theorem deviation_apply (a : Group3) (t : F.Tone) (y : Table.Map F.Tone) :
    deviation a t y = y t - polarity a.2 t.val.val * y (Cubic.tone a t) := rfl

def Respects (g : Filter ℕ) (N : ℕ → ℕ) (F : Flow.Frame κ)
    (p : Family ℕ X (Table.Map F.Tone)) : Prop :=
  ∀ L k : ℕ, ∃ c > (0:ℝ), ∀ᶠ s in g, ∀ i ≤ k, ∀ (x : X), ‖x‖ ≤ 1 →
    ∀ (a : Group3) (t : F.Tone), t.val.val.1 ≤ L →
      |deviation a t (p s i (fun _ => x))| ≤ 3*exp (-c*N s)

private theorem three {x y z t p c d m : ℝ} (hm : 0 ≤ m) (hp : |p| = 1)
    (hx : |x-y| ≤ exp (-c*m)) (hy : |y-p*z| ≤ exp (-d*m))
    (ht : |t-z| ≤ exp (-c*m)) : |x-p*t| ≤ 3*exp (-min c d*m) := by
  have h₁ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (min_le_left c d)) hm)
  have h₂ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (min_le_right c d)) hm)
  have he : |p*z-p*t| ≤ exp (-c*m) := by
    rw [← mul_sub,abs_mul,hp,one_mul,abs_sub_comm]
    exact ht
  refine (abs_sub_le _ y _).trans ((add_le_add hx ((abs_sub_le _ (p*z) _).trans
    (add_le_add hy he))).trans ?_)
  linarith only [h₁,h₂]

variable {Λ Y : Type*} [NormedAddCommGroup Y] {m : ℕ}
    {b : Module.Basis (Fin m) ℝ X} {f : Fin m → MvPowerSeries (Fin m) ℂ}
    {φ : X → Y} {Z : X → Table.Map F.Tone} {read : Λ → X} {step : Λ → Λ}
    {d : ℕ → X} {v : Family ℕ X X}

variable [Fintype κ] [DecidableEq κ] {M : Flow.Mark.Book κ}
    {y : ℕ → ℕ → List Signal.Mark → X → Direction}

local notation "seen" => Short.read M.unit M.base M.left M.right y

theorem observed (e : Coupling.Observed g w J F u r z seen K b f φ Z read step d v)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hF : 1 ≤ F.cost)
    (hs : Arm.Stage g F (Meet.Weight.threshold w J) (actual w J) seen r G K H)
    (h : Cubic.View g F M (Meet.Weight.threshold w J) (actual w J) y) :
    Respects g (actual w J) F e.raw := by
  intro L k
  obtain ⟨c,hc,h₁⟩ := accuracy e hw hJ hF hs k
  obtain ⟨d',hd,h₂⟩ := view hw (Coupling.graph_room hw hJ) hF h u L k
  refine ⟨min c d',lt_min hc hd,?_⟩
  filter_upwards [h₁,h₂] with s hn he i hi x hx a t ht
  rw [deviation_apply]
  exact three (Nat.cast_nonneg _) (Flow.Mark.Orbit.abs_polarity ..) (hn i hi x t)
    (he i hi x hx a t ht) (hn i hi x (Cubic.tone a t))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
