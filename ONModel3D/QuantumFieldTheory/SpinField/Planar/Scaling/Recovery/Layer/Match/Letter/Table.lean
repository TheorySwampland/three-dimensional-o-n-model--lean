module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Letter.Rule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A fixed table and a deterministic candidate for the coarse
signals. Its discrepancy to the target rule is paid under the
same free law as the sampling error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Draw

open MeasureTheory StatisticalMechanics
open UniqueCFT.Report (Law)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (State)
open Band.Tree (combine grouped one)
open Letter (Sensor Word)
open Letter.Change (free)
local notation "Ω" => SpinConfiguration 2

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
  {T : (I → ℝ) → Law B} {K : ℝ}

theorem Stable.continuous (h : Stable T K) (b : B) :
    Continuous fun x => (T x).mass b := by
  suffices LipschitzWith (Real.toNNReal K) (fun x => (T x).mass b) from this.continuous
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ h.nonneg,Real.dist_eq,dist_eq_norm,norm_sub_rev x y]
  exact (Finset.single_le_sum (f := fun a => |(T x).mass a - (T y).mass a|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ b)).trans (h.bound x y)

theorem Stable.integrable (h : Stable T K) {o : Site} {L : ℕ} (π : State)
    (Q : Sensor B o L) (i : Site) {Y : Ω → I → ℝ} (hy : Continuous Y) :
    Integrable (fun σ => variation (T (Y σ)) (Q.read σ i)) π.toMeasure := by
  refine integrable_finsetSum _ fun a _ => ?_
  have hi := ((h.continuous a).comp hy).integrable_of_hasCompactSupport (.of_compactSpace _)
    (μ := π.toMeasure)
  refine (hi.sub (show Integrable (fun σ => (Q.read σ i).mass a) π.toMeasure from ?_)).abs
  refine (integrable_const (1:ℝ)).mono' (Q.measurable i a).aestronglyMeasurable
    (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs,abs_of_pos ((Q.read σ i).positive _)]
  exact (Q.read σ i).le_one _

def signals (m : ℕ) (H : Fin 2 → A → ℝ) (z : ℝ) (w : I → Site → ℝ)
    (j : I → Fin 2) (a : Word A m) : I → ℝ := fun d => reading m H z (w d) (j d) a

def step (m : ℕ) (H : Fin 2 → A → ℝ) (z : ℝ) (w : I → Site → ℝ)
    (j : I → Fin 2) (T : (I → ℝ) → Law B) (_ : Site) (a : Word A m) :=
  T (signals m H z w j a)

def predicted (o : Site) (l m : ℕ) (u : Site → ℝ) (z : ℝ)
    (w : I → Site → ℝ) (j : I → Fin 2) (c : ℝ) (i : Site) (σ : Ω) : I → ℝ :=
  fun d => c * target o l m u z (w d) (j d) i σ

omit [Fintype I] in
theorem continuous_predicted (o : Site) (l m : ℕ) (u : Site → ℝ) (z : ℝ)
    (w : I → Site → ℝ) (j : I → Fin 2) (c : ℝ) (i : Site) :
    Continuous (predicted o l m u z w j c i) :=
  continuous_pi fun _ => continuous_const.mul (continuous_target ..)

def Fit {o : Site} {L : ℕ} (T : (I → ℝ) → Law B) (Q : Sensor B o L)
    (Y : Site → Ω → I → ℝ) (V : Finset Site) (η : ℝ) : Prop :=
  ∀ v ∈ V, ∀ i ∈ move v (box 3),
    (∫ σ, variation (T (Y i σ)) (Q.read σ i) ∂(free o L v).toMeasure) ≤ η

variable {o : Site} {l m : ℕ} {P : Sensor A o l} {Q : Sensor B o (combine m l)}
  {V : Finset Site} {ε ξ : ℝ} {Y : Site → Ω → I → ℝ} {H : Fin 2 → A → ℝ} {z : ℝ}
  {w : I → Site → ℝ} {j : I → Fin 2}

theorem Stable.close (h : Stable T K) (hy : ∀ i, Continuous (Y i))
    (ht : Fit T Q Y V (ε/2)) (hp : K * (Fintype.card I * ξ) ≤ ε/2)
    (hx : ∀ v ∈ V, ∀ i ∈ move v (box 3), ∀ d, (∫ σ, error (grouped P m) i
      (reading m H z (w d) (j d)) (fun τ => Y i τ d) σ
      ∂(free o (combine m l) v).toMeasure) ≤ ξ) :
    (one P m (step m H z w j T)).output.Close Q V ε := by
  intro v hv i hi
  refine (h.transfer (P := grouped P m) (Y := Y i) (X := signals m H z w j)
    (fun d => ((continuous_apply d).comp (hy i)).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (h.integrable _ Q i (hy i)) (ht v hv i hi) (fun _ => le_rfl) (hx v hv i hi)).trans ?_
  linarith only [hp]

theorem precision (I : Type) [Fintype I] (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ ξ : ℝ, 0 < ξ ∧ K * (Fintype.card I * ξ) ≤ ε/2 := by
  let t := K * Fintype.card I
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨ε / (2*(t+1)),by positivity,?_⟩
  rw [← mul_assoc]
  change t * (ε / (2*(t+1))) ≤ ε/2
  field_simp
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Draw
end
