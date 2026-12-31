module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each removed density gives a single exterior reading for all displacements of the inner test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Finset hiding expect
open Recovery.Smooth.Exterior (information outside)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {μ : FieldLaw 2} {U : Reader A} {T : ℕ → Tilt A} {P : ℕ → Sensor (Field 2) A}
    {L : ℕ} {δ K B : ℝ}

def outer (T : ℕ → Tilt A) (P : ℕ → Sensor (Field 2) A) (L : ℕ) (S : ℕ → Finset Site)
    (k n : ℕ) := value (P (L*(n+1))) ((T (L*(n+1))).density (S n) k)

theorem Placement.outer_known (h : Placement μ U P T) (hL : 16 ≤ L)
    {S : ℕ → Finset Site} (hs : ∀ᶠ n in atTop, window n ⊆ S n) (k : ℕ) :
    ∀ᶠ n in atTop, Measurable[information (outside (radius n))] (outer T P L S k n) := by
  filter_upwards [h.far L hL,hs] with n hn he
  refine signed_local _ (Tilt.density_support _ _ _) ?_
  intro i hi
  exact hn i (mem_sdiff.mp hi).1 (mt (@he i) (mem_sdiff.mp hi).2)

/-- The exponent base is independent of the displacement and of the deleted set. -/
theorem outer_growth (hd : ∀ m, (T m).Disk δ K) (hb : 0 < B)
    (hc : ∀ᶠ m in atTop, ((T m).zone.card:ℝ) + 1 ≤ B^m)
    (P : ℕ → Sensor (Field 2) A) (hL : 16 ≤ L) (k : ℕ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ᶠ n in atTop, ∀ S ω,
      |outer T P L S k n ω| ≤ C * R^n := by
  have hδ := (hd 0).pos
  let R := (B^L)^k
  have hr : 0 < R := by unfold R; positivity
  refine ⟨3 * (2/δ)^k * R,R,by positivity,hr,?_⟩
  filter_upwards [((rate_top hL).comp (tendsto_add_atTop_nat 1)).eventually hc] with n hn S ω
  refine signed_bound _ (fun w => ((hd (L*(n+1))).growth (S n) w hn k).trans_eq ?_) ω
  dsimp only [R,Function.comp_apply]
  rw [pow_mul B L,show 2 * (B ^ L) ^ (n + 1) / δ = 2/δ * (B^L)^(n+1) by ring,
    mul_pow,← pow_mul,Nat.mul_comm (n+1),pow_mul,pow_succ]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
