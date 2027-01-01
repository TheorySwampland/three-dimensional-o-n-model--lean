module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Moving
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Test each row on a moving cube, paying only the uniform
polynomial estimate on finite signed tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window

open Filter Asymptotics Finset Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Meet.Taylor (slow_add slow_const slow_pow slow_of_poly)
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m N i : ℕ} {l g : Filter ℕ} {w J a : ℕ → ℝ}
    {F : ℕ → Row (Test.tests A) X} {R S : ℕ → ℕ}
    {f : ∀ s, (↥(box (R s)) → A) → ℝ} {G : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {C : ℝ}

def Prices (g : Filter ℕ) (F : ℕ → Row (Test.tests A) X) : Prop :=
  ∀ k : ℕ, ∃ d : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ s in g, ∀ v,
    Test.Spatial ((F s).terms k v) d (C * ∏ i, ‖v i‖)

theorem prices [MeasurableSpace A] [BorelSpace A] {z : ℕ → Letters A}
    (u : ∀ k, Word.Arm.Sampling X (k+1)) (h : Ray.priced g z G) :
    Prices g (fun j => Ray.row u (G j)) := by
  intro k
  cases k with
  | zero =>
    refine ⟨0,0,le_rfl,.of_forall fun s v n => ?_⟩
    rw [Row.zero,_root_.zero_apply,Test.block,ContinuousLinearMap.zero_comp,norm_zero,
      zero_mul,zero_mul]
  | succ k =>
    obtain ⟨m,d,B,hB,hc⟩ := h k
    refine ⟨d,‖(u k).restore‖*B,mul_nonneg (norm_nonneg (u k).restore) hB,?_⟩
    filter_upwards [hc,h.unit k] with j hj hu v
    rw [Ray.terms _ _ hu]
    exact Ray.restore_bound _ _ hB (fun x hx => (hj x hx).spatial hB) v

def evaluate (R : ℕ) (f : (↥(box R) → A) → ℝ) : Test.Dual A →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ ((Test.tests A).expand (box R) f)

theorem eval_bound {d : Test.Dual A} (h : Test.Spatial d k C)
    {f : (↥(box N) → A) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    ‖evaluate N f d‖ ≤ C * (1+((N+1:ℕ):ℝ))^k := by
  have hf' : ‖f‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => by
    rw [Real.norm_eq_abs]
    exact hf x
  have he := (Test.block d (N+1)).le_opNorm_of_le hf'
  erw [Test.block_apply,mul_one] at he
  exact he.trans (h _)

theorem cost (ha : PositiveScale l a)
    (hR : Slow l a (fun s => (R s:ℝ))) (k : ℕ) (C : ℝ) :
    Slow l a (fun s => C * (1+((R s+1:ℕ):ℝ))^k) := by
  simp only [Nat.cast_add,Nat.cast_one]
  exact (slow_const ha C).mul (slow_pow ha (slow_add (slow_const ha 1)
    (slow_add hR (slow_const ha 1))) k)

def functional (F : ℕ → Row (Test.tests A) X) (i : ℕ → ℕ)
    (R : ℕ → ℕ) (f : ∀ s, (↥(box (R s)) → A) → ℝ) :=
  Green.observe (fun s => evaluate (R s) (f s)) (fun s => (F (i s)).terms)

theorem controlled (ha : PositiveScale l a)
    (hF : Prices g F) {j : ℕ → ℕ} (hj : Tendsto j l g)
    (hR : Slow l a (fun s => (R s:ℝ))) (hf : ∀ᶠ s in l, ∀ x, |f s x| ≤ 1) :
    Controlled l a (functional F j R f) := by
  intro k δ hδ
  obtain ⟨d,C,hC,ht⟩ := hF k
  refine IsBigO.trans ?_ (cost ha hR d C δ hδ)
  refine IsBigO.of_norm_eventuallyLE ?_
  filter_upwards [hj.eventually ht,hf] with s ht hf
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  refine (eval_bound (ht v) hf).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
end
