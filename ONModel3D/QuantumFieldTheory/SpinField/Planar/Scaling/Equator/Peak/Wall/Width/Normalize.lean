module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Initial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Peak and step amplitudes pay for a coherent radial family on the
full physical space. The order-five growth bound at small radii may
depend on the exterior system. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width

open Filter Set Stress.Fixed
open Selection
open Selection.Threshold (Fiber)
open Selection.Observation.Estimate.Discrete (Raw signal)
open Speed (error exponential)
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Mixing (Priced)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Delete.Exterior (System)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open scoped Topology

variable {f : ℝ → ℝ} {T : Template f} {t a : ℕ → ℝ} {b : ℝ}

/-- One amplitude sequence for the table at all small radii. -/
structure Normalized (T : Template f) (t a : ℕ → ℝ) : Prop where
  top : Tendsto t atTop atTop
  positive : ∀ i, 0 < a i
  price : ∀ b ∈ Ioc (0:ℝ) (1/4), ∀ᶠ i in atTop,
    prediction (T.X (t i)) (initial b (t i)) ≤ T.A * a i / b ^ 5

def normalized (T : Template f) (t a : ℕ → ℝ) (i : ℕ) : Observable := (a i)⁻¹ • T.X (t i)

section Table

variable {V : ℝ → Raw} {T : Template (signal V)} {α κ ξ t₀ K β ν : ℝ}
    (h : Table V T α κ ξ t₀ K)

include h in
theorem peak (hβ : 0 < β) (hβξ : β < ξ) (hν : ν ∈ Ioc (0:ℝ) 1)
    (ht : Tendsto t atTop atTop)
    (hp : ∀ i, exponential (signal V) t₀ ν (t i) ≤ 2 * signal V (t i))
    (he : ∀ i, error β (t i) ≤ signal V (t i)) : Normalized T t (signal V ∘ t) :=
  ⟨ht,fun i => (Speed.error_pos ..).trans_le (he i),fun _ hb =>
    h.initial_wall hβ hβξ hb ht (ρ := fun _ => ν) (.of_forall fun _ => hν)
      (.of_forall hp) (.of_forall he)⟩

include h in
theorem sample {Z : Type*} [TopologicalSpace Z] {Y : ℝ → Z} {F O : Set Z} {m : Z → ℝ}
    {E : Correction Y F O m (signal V) t₀} (hβξ : E.β < ξ) {z : ℕ → Sample}
    (hz : ∀ i, Sample.Valid E (z i)) (ht : Tendsto (Sample.depth ∘ z) atTop atTop) :
    Normalized T (fun i => (z i).j) (Sample.size E ∘ z) :=
  ⟨tendsto_atTop_mono (fun i => (hz i).depth_le) ht,fun i => (hz i).size_pos,
    fun _ hb => h.step hβξ hb hz ht⟩

end Table

theorem Normalized.priced (h : Normalized T t a) (hb : b ∈ Ioc (0:ℝ) (1/4)) :
    Priced atTop (fun i => ⌊b*terminal (t i)⌋₊) (normalized T t a) (T.A/b^5) := by
  filter_upwards [h.top.eventually T.bounded,h.top.eventually (T.localize b hb.1),h.price b hb]
    with i hi hs hp
  refine ⟨hi.smul _,fun _ _ he => congrArg ((a i)⁻¹ * ·) (hs he),?_⟩
  have ha := h.positive i
  rw [normalized,prediction_smul,abs_of_pos (inv_pos.mpr ha)]
  exact (mul_le_mul_of_nonneg_left hp (inv_pos.mpr ha).le).trans_eq (by field_simp)

variable {u : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E] {C : Frame P (u : Filter ℕ)}
    {S : Thermal.Exclusion.Delete.Exterior.Motion P} {k : ℕ} {A : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : P.E → H} {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}

theorem Normalized.orbit (h : Normalized T t a) (hu : (u : Filter ℕ) ≤ atTop)
    (he : Evolution C S (terminal ∘ t) j J l p)
    (hs : System C S (terminal ∘ t) k A) (ht : Current.BoundedTwist) :
    ∃ x : ℝ → H, Coherent J l p x ∧
      (∀ s > 0, Reading C (terminal ∘ t) j (normalized T t a) s (output J l p s (x s))) ∧
      ∃ B : ℝ, ∀ s ∈ Ioc (0:ℝ) 1, s^5 * ‖x s‖ ≤ B := by
  have hn := (tendsto_terminal.comp h.top).mono_left hu
  have hp {b : ℝ} (hb : b ∈ Ioc (0:ℝ) (1/4)) : 0 < T.A / b^5 :=
    div_pos T.pos (pow_pos hb.1 _)
  obtain ⟨x,hx,hread,hbound⟩ := he.orbit hs ht hn (X := normalized T t a)
    fun _ hb => ⟨_,hp hb,(h.priced hb).filter_mono hu⟩
  refine ⟨x,hx,hread,A*T.A*(Mixing.factor k)^5,fun s h₀ => ?_⟩
  have hf := Mixing.factor_pos k
  have hb : s / Mixing.factor k ∈ Ioc (0:ℝ) (1/4) :=
    ⟨div_pos h₀.1 hf,(div_le_iff₀ hf).mpr (by linarith only [h₀.2,hs.separated])⟩
  have hv := hbound _ hb.1 _ (hp hb) ((h.priced hb).filter_mono hu)
  rw [mul_div_cancel₀ _ hf.ne'] at hv
  have h₁ := h₀.1
  exact (mul_le_mul_of_nonneg_left hv (pow_pos h₁ 5).le).trans_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width
end
