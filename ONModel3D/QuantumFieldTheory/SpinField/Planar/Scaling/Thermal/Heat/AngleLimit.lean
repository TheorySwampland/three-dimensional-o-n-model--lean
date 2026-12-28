module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Limit

/-! Transport the signed double-angle inequality first along relabeling
of charges and then to the full free lattice, at an arbitrary nonnegative
inverse temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Angle

open Filter StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge.Arm (readCharge relabel)
open NonGaussian.Bridge.Separation (projection tendsto_full)
open NonGaussian (betaChi)
open scoped Topology

variable {I D : Type} {p r : Charge I}

/-- Relabeling the test charges need not be injective. -/
theorem Positive.pullback (f : Charge I →* Charge D) {w : Charge D → ℝ}
    (h : Positive w (f p) (f r)) : Positive (w ∘ f) p r := by
  intro J _ s c
  simpa only [Function.comp_apply, entry, pair, map_mul, map_div] using h (f ∘ s) c

theorem Positive.limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {v : ι → Charge I → ℝ} {w : Charge I → ℝ}
    (hv : ∀ s, Tendsto (fun i => v i s) l (𝓝 (w s)))
    (hp : ∀ᶠ i in l, Positive (v i) p r) : Positive w p r := by
  intro J _ s c
  have ht (a b : Charge I) :
      Tendsto (fun i => pair (v i) a b) l (𝓝 (pair w a b)) :=
    ((hv _).add (hv _)).div_const _
  have hu (a b : Charge I) :
      Tendsto (fun i => entry (v i) p r a b) l (𝓝 (entry w p r a b)) :=
    ((hv _).mul (ht _ _)).sub ((ht _ _).mul (hv _))
  refine ge_of_tendsto (tendsto_finsetSum _ fun i _ =>
    (tendsto_finsetSum _ fun j _ => (hu (s i) (s j)).const_mul (c j)).const_mul (c i)) ?_
  filter_upwards [hp] with i hi using hi s c

/-- Free state version of double-angle positivity with arbitrary real
coefficients on any fixed finite list of magnetic words. -/
theorem free {β : ℝ} (hβ : 0 ≤ β) (p r : Charge Site) :
    Positive (readCharge (freeState β)) p r := by
  let q (n : ℕ) := (NonGaussian.Bridge.Separation.volume betaChi ∅ n).charge
  let f (n : ℕ) := relabel (projection ∅ n)
  let v (n : ℕ) := XY.fourier (q n) (fun _ => β) ∘ f n
  have ht (s : Charge Site) : Tendsto (fun n => v n s) atTop
      (𝓝 (readCharge (freeState β) s)) :=
    tendsto_full (β := betaChi) ∅ hβ s
  intro J _ s c
  refine Positive.limit (p := p) (r := r) (v := v) ht ?_ s c
  refine Eventually.of_forall fun n => ?_
  intro K _ x a
  exact Positive.pullback (p := p) (r := r) (f n)
    (w := XY.fourier (q n) (fun _ => β)) (positive (q := q n) (fun _ => hβ) _ _) x a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Angle
