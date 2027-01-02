module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Accuracy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.View
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The weighted readings at both rotated labels have exactly the same
cost and activity threshold. This leaves an exponentially small
difference on the common terminal layer. -/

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

theorem active_top (hw : PositiveScale g w) (hr : Room g w A N) : Tendsto N g atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [hw.window_top.eventually_ge_atTop (m:ℝ),hr.interior 1] with s hs h
  have hd := Meet.lower_depth w 1 s
  rw [Nat.cast_one,one_mul] at hd
  exact (Nat.cast_le.mp (hs.trans hd)).trans h

theorem load_rotate (a : Group3) (t : F.Tone) (β : ℝ) :
    Layer.load F β (Cubic.tone a t) = Layer.load F β t := by
  rw [Layer.load,Layer.load,Flow.load,Flow.load]
  refine congrArg₂ (· * ·) ?_ (congrArg (fun y => exp (β*y)) (Cubic.expense a F.ratio.val t.val.val))
  simp only [Cubic.tone,Flow.count,Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.family,
    Function.comp_apply,Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.marks]
  rfl

variable [Fintype κ] [DecidableEq κ] {M : Flow.Mark.Book κ}
    {Y : ℕ → ℕ → List Signal.Mark → X → Direction}

local notation "obs" => Short.read M.unit M.base M.left M.right Y

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem view (hw : PositiveScale g w) (hr : Room g w A N) (hF : 1 ≤ F.cost)
    (h : Cubic.View g F M A N Y) (u : Flow.Wide) (L k : ℕ) :
    ∃ c > (0:ℝ), ∀ᶠ s in g, ∀ i ≤ k, ∀ (x : X), ‖x‖ ≤ 1 →
      ∀ (a : Group3) (t : F.Tone), t.val.val.1 ≤ L →
      |masked F u A N obs s i x t -
        polarity a.2 t.val.val * masked F u A N obs s i x (Cubic.tone a t)| ≤ exp (-c*N s) := by
  obtain ⟨D,hD,c,hc,h₁⟩ := h.last (active_top hw hr) L k
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [h₁,hr.depths D hD,normalize hr hF u hc 0] with s hs hd he i hi x hx a t ht
  rw [masked,masked,Cubic.size]
  by_cases hA : F.size t ≤ A s
  · rw [ite_eq_left hA,ite_eq_left hA,load_rotate,mul_left_comm,← mul_sub]
    refine he t hA _ ?_
    rw [zero_mul,zero_sub,← neg_mul]
    have ha := hs t hA ht ((start_mono hD hA).trans hd) x hx a
    have hb := (coeff_le_radius realNorm k 1 hi _).trans ha
    simpa only [realNorm_eq,map_sub,coeff_C_mul,abs_one,one_pow,mul_one] using hb
  rw [ite_eq_right hA,ite_eq_right hA,mul_zero,sub_self,abs_zero]
  exact (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
