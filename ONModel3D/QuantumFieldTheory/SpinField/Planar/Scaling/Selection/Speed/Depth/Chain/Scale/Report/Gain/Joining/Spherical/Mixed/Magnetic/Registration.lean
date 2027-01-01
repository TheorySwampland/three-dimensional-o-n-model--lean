module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Registered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compare the real strong-sheet scalar directly to the graph
weight used by the space of registered measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal Pocket
open Real (exp)
open Speed.Depth.Radial.Magnetic.Word
variable {κ : Type} [Fintype κ] {F : Frame κ} {b : Book κ}
    {o : F.Tables} {t : Grade.Gain F o} {η : Wide} {A C Δ K M : ℝ}
    {w : Atlas.Space}

local notation "χ" => AddMonoidHom.id ℝ
local notation "B" => F.ratio.val
local notation "S" => Grade.Sample t b η C A Δ

open Projection.Registration (Model)
variable {m : Model F} {g : Graph} {s : ℝ}
local notation "K₀" => width F b
local notation "H₀" => bound F Δ
local notation "A₀" => mark t η
local notation "C₀" => base t η
local notation "P₀" => height C η
local notation "D₀" => slope F η
local notation "M₀" => itemCost F (K₀) M (C₀) (H₀) (P₀) (A₀) (D₀) m.loss (stretchBy m (K₀))

omit [Fintype κ] in
theorem paid (hM : 0 ≤ (M₀)) (hc : (M₀) ≤ m.cost) (ha : (A₀) ≤ m.mark)
    (hl : η.val * surface (K₀) ≤ m.loss) (g : Graph) (s : ℝ) :
    (M₀)^g.word.1*(A₀)^count g.word.2 *
      exp (m.loss*count g.word.2 + (D₀)*surface (K₀)*g.gap s) ≤ m.price s g := by
  have hp := mark_pos t η
  have h₁ := pow_le_pow_left₀ hM hc g.word.1
  have h₂ := pow_le_pow_left₀ hp.le ha (count g.word.2)
  refine mul_le_mul (mul_le_mul h₁ h₂ (pow_pos hp _).le (pow_pos m.cost_pos _).le)
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      (mul_nonneg (pow_pos m.cost_pos _).le (pow_pos m.mark_pos _).le)
  have hi := mul_le_mul_of_nonneg_right hl
    (mul_nonneg (gapRate_pos B).le (show 0 ≤ g.gap s from Atlas.Gap.nonneg ..))
  unfold slope Projection.Registration.Model.extent
  linarith only [hi,m.loss_pos,mul_nonneg m.loss_pos.le (Nat.cast_nonneg (α := ℝ) g.word.1)]

theorem positive (p : S)
    (hc : Cost b p.L p.D F χ w (K₀) (C₀) (H₀) M (A₀) (P₀) (D₀)) :
    0 ≤ (M₀) := by
  have hu := zero_lt_one.trans_le (hc.rate.large.trans hc.base)
  have hh := m.loss_pos
  unfold itemCost
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end

/-! Bound both readings of every registered label by its actual
price, uniformly across the given collection of real samples. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal Pocket
open Real (exp)
open Speed.Depth.Radial.Magnetic.Word
variable {κ : Type} [Fintype κ] {F : Frame κ} {b : Book κ}
    {o : F.Tables} {t : Grade.Gain F o} {η : Wide} {A C Δ K M : ℝ}
    {w : Atlas.Space}

local notation "χ" => AddMonoidHom.id ℝ
local notation "B" => F.ratio.val
local notation "S" => Grade.Sample t b η C A Δ

open Projection.Registration (Model)
variable {m : Model F} {g : Graph} {s : ℝ}
local notation "K₀" => width F b
local notation "H₀" => bound F Δ
local notation "A₀" => mark t η
local notation "C₀" => base t η
local notation "P₀" => height C η
local notation "D₀" => slope F η
local notation "M₀" => itemCost F (K₀) M (C₀) (H₀) (P₀) (A₀) (D₀) m.loss (stretchBy m (K₀))

variable {ι : Type} {x : ι → Atlas.Space} {I : Finset ι}

def globalAt (p : S) (m : Model F) (g : Graph) :=
  g.value (Graph.chosen m.guard B g) b p.L p.D F

def localAt (p : S) (z : Atlas.Space) (g : Graph) := g.value z b p.L p.D F

theorem registration (t : Grade.Gain F o) (b : Book κ) (η : Wide)
    (C A Δ : ℝ) (hf : Fit F) (he : F.ends = b.ends) :
    ∃ M > (0:ℝ), ∀ m : Model F,
      itemCost F (width F b) M (base t η) (bound F Δ) (height C η) (mark t η) (slope F η) m.loss (stretchBy m (width F b)) ≤ m.cost →
      (mark t η) ≤ m.mark → η.val * surface (width F b) ≤ m.loss →
      ∀ (p : Grade.Sample t b η C A Δ) {ι : Type} {x : ι → Atlas.Space} {I : Finset ι} {s : ℝ} {g : Graph},
      m.Valid x s I g → 0 < s → m.radius*s ≤ 1 →
      (s ≤ 1 → |globalAt p m g| ≤ farCost (width F b) (height C η) (slope F η) (Atlas.Gap.allowance*(s^3)⁻¹) *
        m.price s g) ∧
      ∀ z, ‖z‖ = 1 → g.Cap B s z → m.guard*s ≤ 1 →
        |localAt p z g| ≤ farCost (width F b) (height C η) (slope F η) (125*(Atlas.Gap.outerCost*Real.log 4)) *
          m.price s g := by
  obtain ⟨M,hM,h⟩ := uniform t b η C A Δ hf he
  refine ⟨M,hM,?_⟩
  intro m hc ha hl p ι x I s g hg hs hm
  have hd := h p _ (Graph.chosen_norm m.guard B g)
  have ht := paid (m := m) (positive p hd) hc ha hl g s
  have hn := hd.pos
  constructor
  · intro hu
    rw [globalAt,← Real.norm_eq_abs]
    exact (worldwide hg hs hm hu m.loss_pos hd).trans
      (mul_le_mul_of_nonneg_left ht (mul_nonneg hn (Real.exp_pos _).le))
  intro z hz hcap hu
  rw [localAt,← Real.norm_eq_abs]
  exact (local_price hg hs hm hcap hu m.loss_pos (h p z hz)).trans
    (mul_le_mul_of_nonneg_left ht (mul_nonneg hn (Real.exp_pos _).le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end
