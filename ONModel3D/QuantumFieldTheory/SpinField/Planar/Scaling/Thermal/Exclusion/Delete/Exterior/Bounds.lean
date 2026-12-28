module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Scale

/-! The free prediction of the near preparation and the limiting
distant pairing give the two scalar bounds with a common constant.
The cut radius is allowed to have a moving rounding error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}

variable {α : Type*} {w : Filter α} {u : α → ℕ} {Q : α → Wall.Pair}
  {P : ℝ × κ × ι → Wall.Pair}

/-- A first prediction estimate for the near source at each fixed
physical radius, before taking any exterior or magnetic test. -/
def Near (w : Filter α) (u : α → ℕ) (Q : α → Wall.Pair) (d : ℝ) : Prop :=
  ∃ A > (0 : ℝ), ∀ s : ℝ, 0 < s → ∀ᶠ i in w,
    DependsOn (Q i).X (box ⌊s * u i⌋₊ : Set Site) ∧ prediction (Q i).X ⌊s * u i⌋₊ ≤ A / s ^ d

def Far (w : Filter α) (u : α → ℕ) (Q : α → Wall.Pair) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ᶠ i in w, DependsOn (Q i).Y {x : Site | s * u i ≤ ‖x‖}

theorem Near.scalar (hx : Near w u Q d) (ht : Current.BoundedTwist) (hn : Tendsto u w atTop) :
    ∃ A > (0 : ℝ), ∀ (r : ℕ → ℕ) (s : ℝ), 0 < s →
      Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 s) →
      ∀ᶠ i in w, DependsOn (Q i).X (box (r (u i) / 2) : Set Site) ∧
        (∫ σ, (Q i).X σ ∂Source.free (r (u i))) ≤ A / s ^ d := by
  obtain ⟨B,hB,h⟩ := hx
  obtain ⟨D,hD,hu⟩ := Source.free_le_prediction ht
  refine ⟨D * B * 8 ^ d,by positivity,?_⟩
  intro r s hs hr
  have hp : 0 < s / 8 := by positivity
  have hl := (tendsto_nat_floor_mul_atTop _ hp).comp hn
  filter_upwards [h (s / 8) hp,hn.eventually (inside hs hr),hl.eventually (eventually_ge_atTop 2)]
    with i hi hcut hi'
  refine ⟨hi.1.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega))),?_⟩
  refine (hu hi' hcut (Q i).X (Q i).near_nonneg hi.1).trans
    ((mul_le_mul_of_nonneg_left hi.2 hD.le).trans_eq ?_)
  rw [Real.div_rpow hs.le (by norm_num : (0:ℝ) ≤ 8)]
  field_simp

theorem Decay.sourceBounds (h : Decay l m N V d C L) (ht : Current.BoundedTwist)
    (hn : Tendsto N l atTop) (hy : Represents l m V d P)
    (hx : Near (limits l m) (fun z => N z.2.2) P d)
    (ho : Far (limits l m) (fun z => N z.2.2) P) :
    ∃ A : ℝ, SourceBounds (limits l m) (fun z => N z.2.2) P d A := by
  obtain ⟨B,hB,h₁⟩ := hx.scalar ht (lift hn)
  obtain ⟨D,_,h₂⟩ := h.scalar ht hn hy
  refine ⟨max B D,lt_max_of_lt_left hB,?_⟩
  intro r s hs hr
  filter_upwards [h₁ r s hs hr,h₂ r s hs hr,ho (2 * s) (by positivity),
    (lift hn).eventually (distant hs hr)] with z hi hj hk hl
  exact ⟨hi.1,hk.mono hl,hi.2.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
    hj.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
