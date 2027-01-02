module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control both probes by the same scale order at every discount. Stability of the leading equation raises that order one step at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

open Filter Meet Network Resolve
open Arm (Sampling)
open Meet.Weight (Coeff)
open scoped Classical Topology

variable {X D E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w γ : ℕ → ℝ} {n : ℕ} {m j : ℤ}
    {f g : ℕ → Observation X D E}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 1536

section

def Order (l : Filter ℕ) (w γ : ℕ → ℝ) (m : ℤ) (f : ℕ → Observation X D E) : Prop :=
  ∀ i, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, Budget (γ i) (f s) (C * w s ^ m)

def Negligible (l : Filter ℕ) (w γ : ℕ → ℝ) (f : ℕ → Observation X D E) : Prop :=
  ∀ m : ℤ, Order l w γ m f

namespace Order

omit [NormedSpace ℝ X] [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem zero (m : ℤ) : Order l w γ m (0 : ℕ → Observation X D E) := by
  intro i
  refine ⟨0,le_rfl,Eventually.of_forall fun s x _ y _ t => ?_⟩
  simp

omit [NormedSpace ℝ X] [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem add (hf : Order l w γ m f) (hg : Order l w γ m g) (hγ : ∀ i, 0 < γ i) :
    Order l w γ m (f+g) := by
  intro i
  obtain ⟨a,ha,h⟩ := hf i
  obtain ⟨b,hb,h'⟩ := hg i
  refine ⟨a+b,add_nonneg ha hb,?_⟩
  filter_upwards [h,h'] with s hs hs'
  rw [add_mul]
  exact hs.add hs' (hγ i)

omit [NormedSpace ℝ X] [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem sub (hf : Order l w γ m f) (hg : Order l w γ m g) (hγ : ∀ i, 0 < γ i) :
    Order l w γ m (f-g) := by
  intro i
  obtain ⟨a,ha,h⟩ := hf i
  obtain ⟨b,hb,h'⟩ := hg i
  refine ⟨a+b,add_nonneg ha hb,?_⟩
  filter_upwards [h,h'] with s hs hs'
  rw [add_mul]
  exact hs.sub hs' (hγ i)

omit [NormedSpace ℝ X] [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem lower (hf : Order l w γ m f) (hw : PositiveScale l w) (hj : j ≤ m) :
    Order l w γ j f := by
  intro i
  obtain ⟨a,ha,h⟩ := hf i
  refine ⟨a,ha,?_⟩
  filter_upwards [h,hw.pos,hw.zero.eventually_le_const zero_lt_one] with s hs hp ht
  exact hs.mono (mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ hp ht hj) ha)

theorem projection (hf : Order l w γ m f) (hγ : ∀ i, 0 < γ i) (p : Probe X D n) :
    Order l w γ m (fun s => p.project (f s)) := by
  obtain ⟨K,hK,hp⟩ := p.mass E
  intro i
  obtain ⟨a,ha,h⟩ := hf i
  refine ⟨K*a,mul_nonneg hK ha,?_⟩
  filter_upwards [h] with s hs
  rw [mul_assoc]
  exact hp (hγ i) hs

omit [NormedSpace ℝ X] [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem replace (hf : Order l w γ m f) (he : ∀ᶠ s in l, f s = g s) :
    Order l w γ m g := by
  intro i
  obtain ⟨a,ha,h⟩ := hf i
  refine ⟨a,ha,?_⟩
  filter_upwards [h,he] with s hs hs'
  exact hs' ▸ hs

end Order

omit [NormedSpace ℝ X] [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem Negligible.test (hf : Negligible l w γ f) (hw : PositiveScale l w) (i M : ℕ) :
    ∀ᶠ s in l, Budget (γ i) (f s) (w s ^ M) := by
  obtain ⟨a,_,h⟩ := hf ((M:ℤ)+1) i
  have hs := hw.zero.const_mul a
  rw [mul_zero] at hs
  filter_upwards [hw.pos,h,hs.eventually_le_const zero_lt_one] with s hp hb he
  apply hb.mono
  rw [zpow_add₀ hp.ne',zpow_natCast,zpow_one,mul_comm (w s ^ M),← mul_assoc]
  exact mul_le_of_le_one_left (pow_pos hp _).le he

end

section

abbrev Operator (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (ℤ → E) →ₗ[ℝ] (ℤ → E)

def act (A : ℕ → Operator E) (f : ℕ → Observation X D E) (s : ℕ) : Observation X D E :=
  fun x y => A s (f s x y)

def Stable (l : Filter ℕ) (w γ : ℕ → ℝ) (A : ℕ → Operator E) : Prop :=
  ∀ i, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ (u : ℤ → E) (a b : ℝ),
    Rated (γ (i+1)) u a → Rated (γ i) (A s u) b → Rated (γ i) u (C*(b+w s*a))

namespace Stable

omit [NormedSpace ℝ X] [NormedSpace ℝ D]

variable {A : ℕ → Operator E}

theorem gain (h : Stable l w γ A) (hw : PositiveScale l w)
    (hf : Order l w γ m f) (ha : Order l w γ (m+1) (act A f)) :
    Order l w γ (m+1) f := by
  intro i
  obtain ⟨C,hC,hc⟩ := h i
  obtain ⟨u,hu,hu'⟩ := hf (i+1)
  obtain ⟨b,hb,hb'⟩ := ha i
  refine ⟨C*(b+u),by positivity,?_⟩
  filter_upwards [hw.pos,hc,hu',hb'] with s hs hk ht he x hx y hy
  have h₀ := hk (f s x y) _ _ (ht x hx y hy) (he x hx y hy)
  rw [show C*(b+u) * w s ^ (m+1) = C*(b * w s ^ (m+1) + w s * (u * w s ^ m)) by
    rw [zpow_add₀ hs.ne',zpow_one]; ring]
  exact h₀

theorem bounded (h : Stable l w γ A) (hw : PositiveScale l w)
    (hf : Order l w γ (-1) f) (ha : Order l w γ 0 (act A f)) : Order l w γ 0 f := by
  simpa only [neg_add_cancel] using
    h.gain hw hf (show Order l w γ (-1+1) (act A f) by rwa [neg_add_cancel])

theorem negligible (h : Stable l w γ A) (hw : PositiveScale l w)
    (hf : Order l w γ 0 f) (ha : Negligible l w γ (act A f)) : Negligible l w γ f := by
  have hn (n : ℕ) : Order l w γ (n:ℤ) f := by
    induction n with
    | zero => exact hf
    | succ n ih =>
      rw [Nat.cast_succ]
      exact h.gain hw ih (ha _)
  exact fun m => (hn m.toNat).lower hw (by omega)

end Stable

theorem act_project (A : ℕ → Operator E) (p : Probe X D n) (f : ℕ → Observation X D E) :
    act A (fun s => p.project (f s)) = fun s => p.project (act A f s) := by
  funext s x y
  have he : p.project (f s) x y =
      ∑ i, ∑ j, Actual.Jet.basis p.table i x • Actual.Jet.basis p.column j y •
        f s (p.table.point i) (p.column.point j) := by
    funext t
    simp only [Probe.project,Probe.expand,Finset.sum_apply,Pi.smul_apply]
  change A s (p.project (f s) x y) = _
  rw [he]
  funext t
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,Probe.project,Probe.expand,act]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
