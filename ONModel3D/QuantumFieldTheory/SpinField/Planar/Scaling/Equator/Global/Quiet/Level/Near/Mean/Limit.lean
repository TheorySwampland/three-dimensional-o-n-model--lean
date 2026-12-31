module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Mean.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Heat.Taylor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Passing a magnetic reading to L¹. A translated upper window
is tested against the same functional as the original one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Mean

open Critical Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Selection.Letter.Packet.Field.Annulus renaming move → shiftField
open MirrorCap.Mean (shifted shifted_apply)
open MirrorCap.Shift (tick)
open Ward (atField Positive)
open scoped Topology InnerProductSpace

open Classical in
def eval (φ : Functional) (F : Point 2 → ℝ) := if h : Integrable F then φ (h.toL1 F) else 0

variable {Q : FieldLaw 2} {c Δ A : ℝ} {F G : Point 2 → ℝ}
    {X Y : Lp ℝ 2 Q.toMeasure} {φ : Functional}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}

theorem apply (φ : Functional) (h : Integrable F) : eval φ F = φ (h.toL1 F) :=
  dite_eq_left h

theorem sub (φ : Functional) (hf : Integrable F) (hg : Integrable G) :
    eval φ (fun x => F x - G x) = eval φ F - eval φ G := by
  change eval φ (F-G) = _
  rw [apply φ hf,apply φ hg,apply φ (hf.sub hg),← map_sub]
  rfl

theorem smul (φ : Functional) (a : ℝ) (hf : Integrable F) :
    eval φ (fun x => a * F x) = a * eval φ F := by
  rw [apply φ hf,apply φ (hf.const_mul a)]
  exact map_smul φ a (hf.toL1 F)

theorem norm (φ : Functional) (hf : Integrable F) : |eval φ F| ≤ ‖φ‖ * ∫ x, |F x| := by
  rw [apply φ hf,← Real.norm_eq_abs,← norm_eq hf]
  exact φ.le_opNorm _

theorem apply_limit {ι : Type*} {l : Filter ι}
    {f : ι → Point 2 → ℝ}
    (φ : Functional) (hf : ∀ i, Integrable (f i)) (hF : Integrable F)
    (hl : Tendsto (fun i => ∫ x, |f i x - F x|) l (𝓝 0)) :
    Tendsto (fun i => eval φ (f i)) l (𝓝 (eval φ F)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun i => ?_)
    (show Tendsto (fun i => ‖φ‖ * ∫ x, |f i x - F x|) l (𝓝 0) by
      simpa only [mul_zero] using hl.const_mul ‖φ‖)
  rw [← sub φ (hf i) hF,Real.norm_eq_abs]
  exact norm φ ((hf i).sub hF)

theorem dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → Point 2 → ℝ}
    (φ : Functional) (hf : ∀ i, Integrable (f i)) (hF : Integrable F)
    (hG : Integrable G) (hb : ∀ i x, |f i x| ≤ G x)
    (ht : ∀ᵐ x, Tendsto (fun i => f i x) l (𝓝 (F x))) :
    Tendsto (fun i => eval φ (f i)) l (𝓝 (eval φ F)) := by
  refine apply_limit φ hf hF ?_
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure (Point 2))) (F := fun i x => |f i x - F x|) (f := fun _ => 0)
    (fun x => G x + |F x|) (.of_forall fun i => ((hf i).sub hF).abs.aestronglyMeasurable)
    (.of_forall fun i => .of_forall fun x => by
      rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hb i x) le_rfl))
    (hG.add hF.abs) (by
      filter_upwards [ht] with x hx
      simpa only [sub_self,abs_zero] using (hx.sub_const (F x)).abs)
  simpa only [integral_zero] using h

theorem at_limit (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (h : Positive hu X) {Z : ℕ → Lp ℝ 2 Q.toMeasure}
    (hz : Tendsto Z atTop (𝓝 Y)) :
    Tendsto (fun n => atField X (Z n)) atTop (𝓝 (atField X Y)) := by
  obtain ⟨σ,hσ,hX⟩ := h.tame hr
  have ht := hz.inner (𝕜 := ℝ) (tendsto_const_nhds (x := Polar.exponential hσ hX))
  simp_rw [Ward.inner] at ht
  simp_rw [Ward.ratio]
  exact ht.div_const _

theorem Law.integrate (h : Law hu X φ) (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    {f : ℕ → RealTest} (hf : ∀ n, HasCompactSupport ⇑(f n))
    (hy : Tendsto (fun n => reading hu (f n)) atTop (𝓝 Y))
    (hF : Integrable F) (hG : Integrable G) (hb : ∀ n x, |f n x| ≤ G x)
    (ht : ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (F x))) :
    eval φ F = atField X Y := by
  have h₁ := dominated (f := fun n => ⇑(f n)) φ
    (fun n => (f n).continuous.integrable_of_hasCompactSupport (hf n)) hF hG hb ht
  refine tendsto_nhds_unique_of_eventuallyEq h₁ (at_limit hr h.positive hy) (.of_forall fun n => ?_)
  dsimp only
  rw [apply φ ((f n).continuous.integrable_of_hasCompactSupport (hf n))]
  exact h.reads (compact (f n) (hf n))

theorem upper_integrable (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hF : Upper (3-Δ) A F) :
    Integrable (future.indicator F) := by
  refine ((Sphere.weight_integrable (d := 3-Δ) (by linarith only [hΔ.2])).const_mul A).mono'
    ?_ (.of_forall fun x => ?_)
  · exact aestronglyMeasurable_of_tendsto_ae _ (fun n => (hF.cut n).continuous.aestronglyMeasurable)
      (.of_forall hF.exhaust.tendsto)
  rw [Real.norm_eq_abs,abs_of_nonneg (indicator_nonneg (fun y _ => hF.nonneg y) x)]
  exact (indicator_le_self' (fun _ _ => hF.nonneg _) x).trans (hF.le x)

theorem Law.upper (h : Law hu X φ) (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hF : Upper (3-Δ) A F)
    (hy : DensityReads hu (future.indicator F) Y) :
    eval φ (future.indicator F) = atField X Y :=
  h.integrate hr (fun n => Upper.cut_compact _ n) (hy.limit hΔ hF.exhaust)
    (upper_integrable hΔ hF) ((Sphere.weight_integrable (d := 3-Δ)
      (by linarith only [hΔ.2])).const_mul A) hF.exhaust.abs_le (.of_forall hF.exhaust.tendsto)

theorem Law.displacement (h : Law hu X φ) (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hF : Upper (3-Δ) A F)
    (hy : DensityReads hu (future.indicator F) Y)
    (hv : ∀ s, MeasurePreserving (shiftField (tick s)) Q.toMeasure Q.toMeasure) (s : ℝ) :
    atField X (Heat.difference Y hv s) =
      eval φ (fun x => future.indicator F (x-tick s)) - eval φ (future.indicator F) := by
  rw [Heat.difference,h.positive.sub_right hr,h.upper hr hΔ hF hy]
  have hv' := measurePreserving_sub_right (volume : Measure (Point 2)) (tick s)
  refine congrArg (· - atField X Y) (h.integrate hr (f := fun n => shifted (tick s) (hF.cut n))
    (fun n => (Upper.cut_compact F n).comp_homeomorph (Homeomorph.subRight (tick s)))
    (Heat.moved _ (hv s) (hy.limit hΔ hF.exhaust)) (hv'.integrable_comp_of_integrable (upper_integrable hΔ hF))
    (hv'.integrable_comp_of_integrable ((Sphere.weight_integrable (d := 3-Δ)
      (by linarith only [hΔ.2])).const_mul A))
    (fun n x => hF.exhaust.abs_le n _) (.of_forall fun x => hF.exhaust.tendsto _)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Mean
end
