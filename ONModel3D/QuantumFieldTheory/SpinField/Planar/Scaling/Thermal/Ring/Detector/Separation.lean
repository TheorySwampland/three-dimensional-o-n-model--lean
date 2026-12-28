module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Original

/-! Passing from the limiting magnetic laws to detections at both marked ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open Filter MeasureTheory NonGaussian
open Delete (observe)
open Delete.Bond (Sample)
open Wall (scale four vacuum)
open Detection (source)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {B K : ℕ} {N : ι → ℕ} {P : ι → Wall.Pair}
    {v : Belt Sample B K} {e : Bool}

/-- Each end can use its own collection of real magnetic windows. Only
their finite-dimensional characteristic functions are tested along the given filter. -/
def Separated (l : Filter ι) (B K : ℕ) (N : ι → ℕ) (P : ι → Wall.Pair) : Prop :=
  ∀ e, ∃ I : Type, Nonempty (Wall.Separation.Phase l (scale B K e) N P I)

/-- Both inequalities use the original source and the original bonds.
The reset constant is chosen before selecting a window or a leg. -/
structure ColourBounds (l : Filter ι) (B K : ℕ) (N : ι → ℕ) (P : ι → Wall.Pair)
    (e : Bool) : Prop where
  crossing : ∀ᶠ i in l, (source (P i)).real
    (four Prod.fst ((observe (P i) B K (N i)).record e))ᶜ ≤ 1 / 16
  reset : ∃ C > (0 : ℝ), ∀ᶠ i in l, ∀ D : Wall.Detector, ∀ k,
    (source (P i)).real (D.error Prod.fst ((observe (P i) B K (N i)).record e)
      (scale B K e) (N i) k) ≤ C * vacuum.real (D.high (scale B K e) (N i))

namespace Separated

theorem of_limit (h : ∀ e, ∃ I : Type,
    Nonempty (Wall.Separation.Limit l (scale B K e) N P I)) : Separated l B K N P := by
  intro e
  obtain ⟨I, ⟨H⟩⟩ := h e
  exact ⟨I, ⟨H.phase⟩⟩

theorem normalize (h : Separated l B K N P) :
    Tendsto (fun i => ∫ σ, (P i).source σ ∂vacuum) l (𝓝 1) := by
  obtain ⟨_, ⟨H⟩⟩ := h false
  exact H.normalize

private theorem one (h : Separated l B K N P) (hc : ColourBounds l B K N P e)
    (hs : v.spin = Prod.fst)
    (hv : ∀ n, v.law n betaChi = Delete.law K (Ring.radius B K n) betaChi) :
    ∃ a > (0 : ℝ), ∀ b ≤ a, Nonempty
      (Wall.Detection l v N (fun i => observe (P i) B K (N i)) b e) := by
  obtain ⟨I, ⟨H⟩⟩ := h e
  obtain ⟨C, hC, hr⟩ := hc.reset
  have hm : ∀ᶠ i in l, (v.law (N i) betaChi).toMeasure.map v.spin = vacuum := by
    apply Eventually.of_forall
    intro i
    rw [hs, hv, Delete.critical_law, Delete.Bond.map_spin]
  let ε := (1 / 16 : ℝ) / (1 + 4 * C)
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε < 1 := (div_lt_iff₀ (by positivity : 0 < 1 + 4 * C)).mpr (by linarith)
  obtain ⟨a, ha, D, hD, hlo, hhi⟩ := H.detector
    (f := fun i => observe (P i) B K (N i)) hm hε he
  refine ⟨a, ha, fun b hb =>
    ⟨⟨D, C, 1 / 16, ε, ε, hC.le, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · have hm' : ε * (1 + 4 * C) = 1 / 16 := div_mul_cancel₀ _ (by positivity)
    linarith only [hm']
  · apply Eventually.of_forall
    intro i
    have hL := (D i).lip_pos
    have hP := (D i).bound_pos
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (hD i)
  · intro δ hδ
    filter_upwards [hc.crossing] with i hi
    rw [Detection.original_eq hs (hv _), hs]
    exact hi.trans (le_add_of_nonneg_right hδ.le)
  · intro δ hδ
    exact hlo.mono fun i hi => hi.le.trans (le_add_of_nonneg_right hδ.le)
  · intro δ hδ
    exact hhi.mono fun i hi => hi.le.trans (le_add_of_nonneg_right hδ.le)
  · intro δ hδ
    filter_upwards [hr] with i hi k
    rw [Detection.original_eq hs (hv _), hs]
    exact (hi (D i) k).trans (le_add_of_nonneg_right hδ.le)

theorem detect (h : Separated l B K N P) (hc : ∀ e, ColourBounds l B K N P e)
    (hs : v.spin = Prod.fst)
    (hv : ∀ n, v.law n betaChi = Delete.law K (Ring.radius B K n) betaChi) :
    ∃ a > (0 : ℝ), ∀ e, Nonempty
      (Wall.Detection l v N (fun i => observe (P i) B K (N i)) a e) := by
  obtain ⟨a, ha, h₀⟩ := h.one (hc false) hs hv
  obtain ⟨b, hb, h₁⟩ := h.one (hc true) hs hv
  refine ⟨min a b, lt_min ha hb, ?_⟩
  rintro (_ | _)
  · exact h₀ _ (min_le_left ..)
  · exact h₁ _ (min_le_right ..)

end Separated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion
