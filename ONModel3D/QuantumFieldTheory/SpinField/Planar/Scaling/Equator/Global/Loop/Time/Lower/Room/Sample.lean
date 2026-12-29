module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Room.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Linarith

/-! A single lattice placement controls every bounded probe lying outside the upper room. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Room

open Set Real Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (test)
open Arm.Slot.Step.Jump
open StatisticalMechanics
open NonGaussian (betaChi)
open scoped Pointwise

open MeasureTheory
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {W H w h ε K : ℝ}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} {X B : Set ℂ}

theorem fitted (t : ℕ → ℝ) (ω : ℕ → Circle × ℂ)
    (hw : w ≤ W) (hh : h ≤ H)
    (hX : Sweep.Window X) (hx : X ⊆ Flat.bar w h)
    (hB : Sweep.Window B) (hd : Disjoint B (Flat.top W H)) :
    Light.Fitted U (test t ω X) (test t ω (Flat.bottom W H)) (test t ω B) := by
  have h₀ := hx.trans (bar_top hw hh)
  have hc := (below_top W H).symm.mono_left h₀
  have hb := hd.symm.mono_left h₀
  filter_upwards with i
  have hn := exp_pos (t i)
  filter_upwards [Plane.Limit.eventually_layer (test t ω X i 0),
    Plane.Limit.eventually_layer (test t ω (Flat.bottom W H) i 0),
    Plane.Limit.eventually_layer (test t ω B i 0)] with n ha hh' hb'
  exact ⟨sites_disjoint (hX.magnify hn) ((Flat.window_bottom ..).magnify hn)
      ((disjoint_image_iff (MulAction.injective₀ hn.ne')).mpr hc) _,
    sites_disjoint (hX.magnify hn) (hB.magnify hn)
      ((disjoint_image_iff (MulAction.injective₀ hn.ne')).mpr hb) _, ha, hh', hb'⟩

theorem price (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop)
    (hk : ∀ᶠ N : ℝ in atTop,
      Flat.one (Plane.entropy ν) (N*W) (N*H) (N*w) (N*h) ≤ K)
    (hε : 0 < ε) :
    ∃ ω : ℕ → Circle × ℂ, (∀ i, (ω i).2 ∈ cell) ∧
      ∀ᶠ i in U, ∀ᶠ n : ℕ in atTop,
        let N := exp (t i)
        Arm.Opening.Finite.fee (Plane.record n ∅) (sites (ω i) (Flat.bar (N*w) (N*h)))
          (sites (ω i) (Flat.bottom (N*W) (N*H)))
          (sites (ω i) (Flat.top (N*W) (N*H) \ Flat.bar (N*w) (N*h))) ≤ K+ε := by
  let N : ℕ → ℝ := fun i => exp (t i)
  choose ω hω hc using fun i => Light.witness hν
    (Flat.window_bar (N i*w) (N i*h)) (Flat.window_bottom (N i*W) (N i*H))
    ((Flat.window_top (N i*W) (N i*H)).sdiff (Flat.window_bar (N i*w) (N i*h))) hε le_rfl
  refine ⟨ω,hω,?_⟩
  filter_upwards [(tendsto_exp_atTop.comp ht).eventually hk] with i hi
  exact (hc i).mono fun n hn => hn.trans (add_le_add hi le_rfl)

theorem sample (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop)
    (hw : w ≤ W) (hh : h ≤ H)
    (hk : ∀ᶠ N : ℝ in atTop,
      Flat.one (Plane.entropy ν) (N*W) (N*H) (N*w) (N*h) ≤ K)
    (hε : 0 < ε) :
    ∃ ω : ℕ → Circle × ℂ, (∀ i, (ω i).2 ∈ cell) ∧
      ∀ {X B : Set ℂ}, Sweep.Window X → X ⊆ Flat.bar w h →
        Sweep.Window B → Disjoint B (Flat.top W H) →
        ∀ᶠ p in Light.mesh U,
          Light.Patch.cost (test t ω X) (test t ω B) p -
            Light.Patch.cost (test t ω X) (test t ω (Flat.bottom W H)) p ≤ K+ε := by
  obtain ⟨ω,hω,hp⟩ := price hν ht hk (half_pos hε)
  refine ⟨ω,hω,fun {X B} hX hx hB hd => ?_⟩
  have hf := fitted (U := U) t ω hw hh hX hx hB hd
  rw [show K + ε = K + ε/2 + ε/2 by linarith only]
  refine hf.approx ?_ _ (half_pos hε)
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
  filter_upwards [hi, Plane.Limit.eventually_layer (sites (ω i) (Flat.bar (N*w) (N*h))),
    Plane.Limit.eventually_layer (sites (ω i) (Flat.bottom (N*W) (N*H))),
    Plane.Limit.eventually_layer
      (sites (ω i) (Flat.top (N*W) (N*H) \ Flat.bar (N*w) (N*h))),
    Plane.Limit.eventually_layer (sites (ω i) (magnify N B))] with n he ha hc hg hb
  change Light.reading _ (sites (ω i) (magnify N X)) (sites (ω i) (magnify N (Flat.bottom W H)))
    (sites (ω i) (magnify N B)) ≤ _
  rw [bottom hn]
  exact (read_le (mul_le_mul_of_nonneg_left hw hn.le) (mul_le_mul_of_nonneg_left hh hn.le)
    _ (hB.magnify hn) hx' hd' ha hc hg hb).trans (he.trans (le_add_of_nonneg_right hδ.le))

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
