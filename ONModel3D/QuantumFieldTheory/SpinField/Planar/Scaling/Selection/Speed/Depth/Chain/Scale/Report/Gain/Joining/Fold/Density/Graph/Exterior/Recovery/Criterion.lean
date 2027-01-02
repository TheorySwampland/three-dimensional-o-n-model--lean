module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Stability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Laurent.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Transfer the lower estimate for the frozen equation to two small perturbations of the rows. The stronger time weight absorbs the loss of one power of the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

open Filter Meet

section

open scoped Topology

variable {E : Type} [NormedAddCommGroup E]
    {γ η a b c C : ℝ} {u z : ℤ → E}
    {l : Filter ℕ} {w : ℕ → ℝ} {B : ℕ → ℕ}

theorem rated_nonneg (hγ : 0 < γ) (h : Rated γ u a) : 0 ≤ a :=
  (mul_nonneg (weight_pos hγ 0).le (norm_nonneg _)).trans (h 0)

theorem relax (hγ : 0 < γ) (he : γ ≤ η) (h : Rated η u b) : Rated γ u b :=
  fun t => (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ.le he t.natAbs)
    (norm_nonneg _)).trans (h t)

theorem rated_add (hγ : 0 < γ) (hu : Rated γ u a) (hz : Rated γ z b) :
    Rated γ (u+z) (a+b) := by
  intro t
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_pos hγ t).le).trans ?_
  rw [mul_add]
  exact add_le_add (hu t) (hz t)

theorem rated_sub (hγ : 0 < γ) (hu : Rated γ u a) (hz : Rated γ z b) :
    Rated γ (u-z) (a+b) := by
  intro t
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (weight_pos hγ t).le).trans ?_
  rw [mul_add]
  exact add_le_add (hu t) (hz t)

theorem growing (hw : PositiveScale l w) (hB : Tendsto B l atTop) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (M : ℕ) :
    ∀ᶠ s in l, ∀ j : ℕ, (B s:ℝ) * window w s ≤ j → a^j ≤ w s^M := by
  obtain ⟨D,hD⟩ := (cutoff hw ha zero_le_one M).exists
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hB
  filter_upwards [hD,hw.large,h.eventually (eventually_ge_atTop D)] with s hs he hb j hj
  simpa only [one_mul] using hs j
    ((mul_le_mul_of_nonneg_right hb (zero_le_one.trans he)).trans hj)

theorem absorb (hC : 0 < C) (h : Rated γ u b)
    (he : ∀ a, Rated γ u a → Rated γ u (C*(c + (2*C)⁻¹*a))) :
    Rated γ u (2*C*c) := by
  let f := fun t => weight γ t * ‖u t‖
  have hb : BddAbove (Set.range f) := ⟨b,by rintro _ ⟨t,rfl⟩; exact h t⟩
  have hr : Rated γ u (sSup (Set.range f)) :=
    fun t => le_csSup hb (Set.mem_range_self t)
  have hg : sSup (Set.range f) ≤ C*(c+(2*C)⁻¹*sSup (Set.range f)) := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t,rfl⟩
    exact he _ hr t
  have h₁ := mul_inv_cancel₀ (show 2*C ≠ 0 by positivity)
  intro t
  exact (hr t).trans (by linarith only [hg,congrArg (· * sSup (Set.range f)) h₁])

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w γ : ℕ → ℝ}
    {C : ℝ} {k : ℕ}
    {H : E →L[ℝ] E} {P Z : (ℤ → E) → ℤ → E}
    {A B : ℕ → Operator E}

def system (H : E →L[ℝ] E) (A B : ℕ → Operator E) (s : ℕ) : Operator E :=
  (LinearMap.pi fun t => H.toLinearMap.comp (LinearMap.proj t)) - A s + B s

def Perturbs (l : Filter ℕ) (w γ : ℕ → ℝ) (A : ℕ → Operator E)
    (P : (ℤ → E) → ℤ → E) : Prop :=
  ∀ i, ∀ ε : ℝ, 0 < ε → ∃ K ≥ (0:ℝ), ∀ᶠ s in l,
    ∀ u U a, Rated (γ (i+1)) u U → Rated (γ i) u a →
      Rated (γ i) (A s u - P u) (ε*a + K*w s*U)

theorem criterion (hw : PositiveScale l w) (hg : ∀ i, 0 < γ i)
    (hmono : ∀ i, γ i ≤ γ (i+1)) (hc : 1 ≤ C)
    (hp : Perturbs l w γ A P) (hz : Perturbs l w γ B Z)
    (he : ∀ i u a b, Rated (γ i) u a →
      Rated (γ i) ((fun t => H (u t)) - P u + Z u) b → Rated (γ i) u (C*b)) :
    Stable l w γ (system H A B) := by
  intro i
  have hC := zero_lt_one.trans_le hc
  let ε := (2*C)⁻¹ / 2
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨K,hK,h⟩ := hp i ε hε
  obtain ⟨L,hL,h'⟩ := hz i ε hε
  refine ⟨2*C*(1+K+L),by positivity,?_⟩
  filter_upwards [hw.pos,h,h'] with s hs ha hb u U b hu hB
  have hU := rated_nonneg (hg (i+1)) hu
  have h₀ := rated_nonneg (hg i) hB
  have h₁ : Rated (γ i) u (2*C*(b+(K+L)*w s*U)) := by
    refine absorb hC (relax (hg i) (hmono i) hu) fun a hA => ?_
    have hr := rated_sub (hg i) (rated_add (hg i) hB (ha u U a hu hA)) (hb u U a hu hA)
    have heq : system H A B s u + (A s u - P u) - (B s u - Z u) =
        (fun t => H (u t)) - P u + Z u := by
      change (fun t => H (u t)) - A s u + B s u + _ - _ = _
      abel
    rw [heq] at hr
    rw [show b+(K+L)*w s*U+(2*C)⁻¹*a =
        b+(ε*a+K*w s*U)+(ε*a+L*w s*U) by unfold ε; ring]
    exact he i u a _ hA hr
  intro t
  have h₂ : 0 ≤ 2*C*(K+L)*b := by positivity
  have h₃ : 0 ≤ 2*C*w s*U := by positivity
  exact (h₁ t).trans (by linarith only [h₂,h₃])

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
