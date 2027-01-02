module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background.Table

/-! A fixed spherical graph uses no auxiliary distance allowance at the reference point. The weak price covers every marked leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ}
open Network Network.Flow Network.Flow.Mark

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {t : Grade.Gain F o}
    {η : Wide} {Y : ℝ → Table.Map F.Tone} {D : ℝ → ((κ → ℝ) →L[ℝ] κ → ℝ)}
    {δ : ℝ → ℝ} {Δ : ℝ}

open Spherical Spherical.Mixed Spherical.Mixed.Terminal
open Spherical.Mixed.Pocket
open Spherical.Mixed.Magnetic (base mark mark_pos slope height scalar_le bound bound_one width)
open Spherical.Projection.Registration (Model)
open Real (exp)

variable {b : Book κ} {C A : ℝ} {ι : Type*} {ℓ : Filter ι} [ℓ.NeBot] {u : ι → ℝ}
    {w : Atlas.Space} {m : Model F} {V : Flow.Family → ℝ}

local notation "S" => Grade.Raw t b η C A Δ
local notation "K₀" => width F b
local notation "H₀" => bound F Δ
local notation "A₀" => mark t η
local notation "C₀" => base t η
local notation "P₀" => height (sheetBound t η (Y 0)) η
local notation "D₀" => slope F η
local notation "M₀" => allowance b (bound F Δ * base t η) (matrixBound (D 0))

namespace Input

variable (e : Input t η Y D δ Δ r)

open Acceleration.Start.Global

variable {α : Type} [Fintype α] (q : α → Atlas.Space) (d : α → ℝ)
    (hd : ∀ i, 0 < d i) {a : Wide}

include hd

theorem zero_graph (hV : Steady F.cost F.period_pos o V)
    (h₀ : Y 0 = F.slice t.sheet η.width) (hf : Fit F) (he : F.ends = b.ends)
    (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : S, Fits Y D δ (u i) p)
    (hc : Admissible t b η (Y 0) (D 0) Δ m) (ha : m.loss ≤ a.val)
    {I : Type} {p : I → Atlas.Space} {J : Finset I} {g : Graph}
    (hg : m.Valid p s J g) (hs : 0 < s) (hm : m.radius*s ≤ 1) (hs' : s ≤ 1) :
    |read 0 (e.value b m g)| ≤ (P₀) * Background.price m q d s a g := by
  have c := e.zero_cost hV h₀ hf he hu hp (Graph.chosen_norm m.guard F.ratio.val g)
  have ht := worldwide hg hs hm hs' m.loss_pos c
  simp only [farCost,zero_mul,Real.exp_zero,mul_one,add_zero] at ht
  have hr : ‖point 0 (e.value b m g)‖ = |read 0 (e.value b m g)| := by
    rw [← Complex.ofReal_zero,real_value,Complex.norm_real,Real.norm_eq_abs]
  rw [← hr]
  obtain ⟨hu',hb⟩ := e.zero_budget c hc
  have hx : (count g.word.2:ℝ) ≤ Background.extent q d s g F := by
    unfold Background.extent
    exact (le_add_of_nonneg_left (add_nonneg zero_le_one (Nat.cast_nonneg _))).trans
      (le_add_of_nonneg_right (mul_nonneg (gapRate_pos _).le
        (Background.extra_nonneg g.initial_pos hd _)))
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ c.pos)
  exact mul_le_mul
    (mul_le_mul (pow_le_pow_left₀ hu' hb _)
      (pow_le_pow_left₀ (mark_pos t η).le hc.2.1 _) (pow_nonneg (mark_pos t η).le _)
      (pow_nonneg m.cost_pos.le _))
    (Real.exp_le_exp.mpr (mul_le_mul ha hx (Nat.cast_nonneg _) a.nonneg))
    (Real.exp_pos _).le (mul_nonneg (pow_nonneg m.cost_pos.le _) (pow_nonneg m.mark_pos.le _))

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
