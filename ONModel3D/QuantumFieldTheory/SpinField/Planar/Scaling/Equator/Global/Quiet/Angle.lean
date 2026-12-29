module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Centre
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Angular transport applies only to the late part of each band. The
corrected peak estimate is needed initially only near quiet limit fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set MeasureTheory Selection.Speed
open scoped Topology

/-- Radius leaving space for all preceding bands and bounded time shifts. -/
def width (D : ℝ) (k : ℕ) : ℝ := (2 * D + 10) * ((k : ℝ) + 1)

variable {D C γ z c : ℝ} {T : ℕ → ℝ} {f : ℝ × ℝ → ℝ}

theorem room (hD : 0 ≤ D) :
    Tendsto (fun i : ℕ => width D i - D * i) atTop atTop := by
  refine tendsto_atTop_mono (fun i => ?_) (Window.radius_room D)
  unfold width Window.radius
  linarith only [hD, mul_nonneg hD (Nat.cast_nonneg i : (0 : ℝ) ≤ i),
    (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

theorem large (hD : 0 ≤ D) : Tendsto (width D) atTop atTop :=
  tendsto_atTop_mono (fun i => sub_le_self _ (mul_nonneg hD (Nat.cast_nonneg i))) (room hD)

theorem small (C D : ℝ) (hγ : 0 < γ) :
    Tendsto (fun k => Window.lossRate C γ k * width D k) atTop (𝓝 0) := by
  have h := (Window.tendsto_loss_radius C (2 * D + 8) hγ).add
    ((Window.summable_lossRate C hγ).tendsto_atTop_zero.mul_const (2 * D + 5))
  rw [zero_mul, add_zero] at h
  refine h.congr fun i => ?_
  dsimp only [width, Window.radius]
  ring

theorem tables (ha : Window.Angle f z c T (Window.lossRate C γ))
    (hγ : 0 < γ) (hD : 0 ≤ D) (hDc : 16 ≤ D * c) :
    Window.Transport (Window.table f z) T (fun i => D * Window.lossRate C γ i) D ∧
    Tables (Window.table f z) T (width D) (Window.lossRate C γ) := by
  obtain ⟨ht, hs⟩ := ha.compare (Window.summable_lossRate C hγ) hD hDc
  exact ⟨ht, large hD, small C D hγ, hs⟩

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {K F O : Set X}
  {S : ℝ → X → X} {m : X → ℝ} {b : ℝ → ℝ} {t₀ κ g : ℝ}
  {E : Peak.Correction Y F O m b t₀}

/-- Only quiet limits must be identified. The common level then covers
every cluster, and the same neighborhood pays the full tail integral. -/
theorem global_of_step {M : ℕ → ℝ → ℝ} {L e w : ℕ → ℝ}
    (hb : Bounded M) (ht : Window.Transport M T w D) (hs : Tables M T L e)
    (hc : Trajectory Y K) (hw : Quiet Y M T L F m) (hf : F ⊆ fixed K S)
    (hO : ∀ P ∈ F, O ∈ 𝓝 P) (he : Peak.Step E κ g) :
    Global K S m b t₀ := by
  obtain ⟨q, hq⟩ := level hb ht hs hc hw hO he.increment.nondecreasing
  have hid := hq.identify hc hw
  have htail := hc.eventually_mem fun P hP => hO P (hid P hP).1
  refine ⟨Subset.antisymm (fun P hP => hf (hid P hP).1) (fun _ hP => hP.1),
    ⟨q, fun P hP => (hid P hP).2⟩, ?_, fun hη hℓ => he.increment.envelope htail hη hℓ⟩
  intro η hη
  obtain ⟨T', hT'⟩ := (he.increment.envelope htail hη zero_lt_one).square
  rcases le_total t₀ T' with hle | hle
  · have hcont := (continuous_exponential hη.le E.nonneg E.bound).pow 2
    rw [← Ioc_union_Ioi_eq_Ioi hle]
    exact IntegrableOn.union (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hT'
  · exact hT'.mono_set (Ioi_subset_Ioi hle)

/-- Combine the logarithmic angular derivative bound with fixed-angle
boundedness and local spectral data near the identified fields. -/
theorem global_of_angle (ha : Window.Angle f z c T (Window.lossRate C γ))
    (hγ : 0 < γ) (hD : 0 ≤ D) (hDc : 16 ≤ D * c)
    (hb : Bounded (Window.table f z)) (hc : Trajectory Y K)
    (hw : Quiet Y (Window.table f z) T (width D) F m) (hf : F ⊆ fixed K S)
    (hO : ∀ P ∈ F, O ∈ 𝓝 P) (he : Peak.Step E κ g) :
    Global K S m b t₀ := by
  obtain ⟨ht, hs⟩ := tables ha hγ hD hDc
  exact global_of_step hb ht hs hc hw hf hO he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
end
