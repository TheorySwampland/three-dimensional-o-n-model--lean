module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Room.Sample

/-! Use the measured room at the current row as an upper bound for
an entire family of exterior comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room

open Set Real Filter MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator Equator.Loop.Time Equator.Arm.Slot.Step.Jump
open Lower.Contact (test)
open Lower.Room (fitted bar top bottom)
open scoped Pointwise

def Fee (b : ℕ → Length.Band) (t : ℕ → ℝ) (U : Ultrafilter ℕ) (W H w h K : ℝ) : Prop :=
  ∀ᶠ i in U,
    let N := exp (t i)
    Flat.one (entropy (b i)) (N*W) (N*H) (N*w) (N*h) ≤ K

variable {b : ℕ → Length.Band} {W H w h ε K : ℝ} {U : Ultrafilter ℕ} {t : ℕ → ℝ}

private theorem witness (β : Length.Band) {A C X : Set ℂ}
    (ha : Sweep.Window A) (hc : Sweep.Window C) (hx : Sweep.Window X)
    (he : 0 < ε) (h : Arm.Buffer.price (entropy β) A C X ≤ K) :
    ∃ ω : Circle × ℂ, ω.2 ∈ Sweep.cell ∧ ∀ᶠ n : ℕ in atTop,
      Arm.Opening.Finite.fee (record β n ∅) (sites ω A) (sites ω C) (sites ω X) ≤ K+ε := by
  obtain ⟨hi,hm⟩ := Arm.Opening.mean (entropy β) ha hc hx
  have hu : ∃ ω : Circle × ℂ, ω.2 ∈ Sweep.cell ∧
      Arm.Opening.reading (entropy β) A C X ω < K+ε := by
    by_contra! hn
    have hb := integral_mono_ae (integrable_const (μ := Sweep.law) (K+ε)) hi
      (ae_mem_cell.mono fun ω hω => hn ω hω)
    rw [integral_const,probReal_univ,one_smul,hm] at hb
    linarith only [hb,h,he]
  obtain ⟨ω,hω,hk⟩ := hu
  refine ⟨ω,hω,?_⟩
  exact ((Arm.Opening.Finite.tendsto (partition β) (sites ω A) (sites ω C) (sites ω X)).eventually_lt_const hk).mono fun _ hn => hn.le

theorem price
    (hk : Fee b t U W H w h K)
    (hε : 0 < ε) :
    ∃ ω : ℕ → Circle × ℂ, (∀ i, (ω i).2 ∈ cell) ∧
      ∀ᶠ i in U, ∀ᶠ n : ℕ in atTop,
        let N := exp (t i)
        Arm.Opening.Finite.fee (record (b i) n ∅) (sites (ω i) (Flat.bar (N*w) (N*h)))
          (sites (ω i) (Flat.bottom (N*W) (N*H)))
          (sites (ω i) (Flat.top (N*W) (N*H) \ Flat.bar (N*w) (N*h))) ≤ K+ε := by
  let N : ℕ → ℝ := fun i => exp (t i)
  choose ω hω hc using fun i => witness (b i)
    (Flat.window_bar (N i*w) (N i*h)) (Flat.window_bottom (N i*W) (N i*H))
    ((Flat.window_top (N i*W) (N i*H)).sdiff (Flat.window_bar (N i*w) (N i*h))) hε le_rfl
  refine ⟨ω,hω,?_⟩
  filter_upwards [hk] with i hi
  exact (hc i).mono fun n hn => hn.trans (add_le_add hi le_rfl)

theorem select
    (hw : w ≤ W) (hh : h ≤ H)
    (hk : Fee b t U W H w h K)
    (hε : 0 < ε) :
    ∃ ω : ℕ → Circle × ℂ, (∀ i, (ω i).2 ∈ cell) ∧
      ∀ {X B : Set ℂ}, Sweep.Window X → X ⊆ Flat.bar w h →
        Sweep.Window B → Disjoint B (Flat.top W H) →
        ∀ᶠ p in Light.mesh U,
          Patch.cost b (test t ω X) (test t ω B) p -
            Patch.cost b (test t ω X) (test t ω (Flat.bottom W H)) p ≤ K+ε := by
  obtain ⟨ω,hω,hp⟩ := price hk (half_pos hε)
  refine ⟨ω,hω,fun {X B} hX hx hB hd => ?_⟩
  have hf := fitted (U := U) t ω hw hh hX hx hB hd
  rw [show K + ε = K + ε/2 + ε/2 by linarith only]
  refine Patch.approx b hf ?_ _ (half_pos hε)
  intro δ hδ
  filter_upwards [hp] with i hi
  let N := exp (t i)
  have hn : 0 < N := exp_pos _
  have hx' : magnify N X ⊆ Flat.bar (N*w) (N*h) := by
    rw [← bar hn]
    exact image_mono hx
  have hd' : Disjoint (magnify N B) (Flat.top (N*W) (N*H)) := by
    rw [← top hn]
    exact (disjoint_image_iff (MulAction.injective₀ hn.ne')).mpr hd
  filter_upwards [hi, Equator.Plane.Limit.eventually_layer (sites (ω i) (Flat.bar (N*w) (N*h))),
    Equator.Plane.Limit.eventually_layer (sites (ω i) (Flat.bottom (N*W) (N*H))),
    Equator.Plane.Limit.eventually_layer
      (sites (ω i) (Flat.top (N*W) (N*H) \ Flat.bar (N*w) (N*h))),
    Equator.Plane.Limit.eventually_layer (sites (ω i) (magnify N B))] with n he ha hc hg hb
  change Light.reading _ (sites (ω i) (magnify N X)) (sites (ω i) (magnify N (Flat.bottom W H)))
    (sites (ω i) (magnify N B)) ≤ _
  rw [bottom hn]
  exact (read_le (b i) (mul_le_mul_of_nonneg_left hw hn.le) (mul_le_mul_of_nonneg_left hh hn.le)
    _ (hB.magnify hn) hx' hd' ha hc hg hb).trans (he.trans (le_add_of_nonneg_right hδ.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room
end
