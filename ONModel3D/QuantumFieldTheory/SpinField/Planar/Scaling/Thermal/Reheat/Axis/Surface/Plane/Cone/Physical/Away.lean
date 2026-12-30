module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Total
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Away
import Mathlib.Tactic.Linarith

/-! Every framed reading can be shifted past a prescribed vertical line.
Prepared vectors followed by positive heat form a total family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Light.Plane (Framed InRect samplePoint rectangle mem_rectangle)
open Recovery.Plane.Cone.Physical (framed_rectangle)


open Light.Plane (nested nested_le count)

variable (b : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

variable {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert b (nested_le U hW) ht
local notation "J" => toWhole b hW ht
local notation "τ" => time b (nested_le U hW) ht
local notation "Ω" => origin b (nested_le U hW) ht
local notation "V∞" => nested U W
local notation "hV" => nested_le U hW


theorem away {P : Light.Patch} {X : Light.Ultra.operators Light.Wave.Layer}
    (hP : Framed (nested U W) t P) (hX : Light.Wave.On (nested U W) P X) (C : ℝ) :
    ∀ᶠ u : ℝ in atTop, ∃ c d : ℂ, C < c.re ∧
      shift b hW ht (u:ℂ) * observe b (nested_le U hW) ht X * shift b hW ht (-(u:ℂ)) ∈
        localNet b (nested_le U hW) ht (rectangle c d) := by
  obtain ⟨K,_,hK⟩ := hP
  filter_upwards [eventually_ge_atTop (C+K+2)] with u hu
  let c : ℂ := ⟨u-K-1,-K-1⟩
  let d : ℂ := ⟨u+K+1,K+1⟩
  let D : Set ℂ := {z | c.re < z.re ∧ c.im < z.im ∧ z.re < d.re ∧ z.im < d.im}
  have hD : IsOpen D :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hsub : D ⊆ rectangle c d := by
    intro z hz
    exact mem_rectangle.mpr ⟨⟨hz.1.le,hz.2.1.le⟩,⟨hz.2.2.1.le,hz.2.2.2.le⟩⟩
  have hpatch : InRect (nested U W) t ((·+(u:ℂ)) ⁻¹' D) P := by
    refine ⟨⟨-K,-K⟩,⟨K,K⟩,?_,framed_rectangle hK⟩
    intro z hz
    obtain ⟨⟨hr,hi⟩,⟨hr',hi'⟩⟩ := mem_rectangle.mp hz
    change u-K-1 < (z+(u:ℂ)).re ∧ -K-1 < (z+(u:ℂ)).im ∧
      (z+(u:ℂ)).re < u+K+1 ∧ (z+(u:ℂ)).im < K+1
    simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero]
    exact ⟨by linarith only [hr],by linarith only [hi],by linarith only [hr'],by linarith only [hi']⟩
  refine ⟨c,d,?_,(localNet_mono b (nested_le U hW) ht hsub) ?_⟩
  · change C < u-K-1
    linarith only [hu]
  exact observation b hW ht (u:ℂ) D hD P X hpatch hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Ray

open Filter Equator.Loop.Time.Light
open Length (Band)

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    {t : ℕ → ℝ} (b : ℕ → Band) (hv : (V : Filter Index) ≤ mesh U)
    (ht : Tendsto t U atTop) {s : ℝ}

local notation "K" => Hilbert b hv ht
local notation "Heat" => time b hv ht ((s : ℂ) * Complex.I)

theorem prepared_ext (hs : 0 < s) {A B : K →L[ℂ] K}
    (he : ∀ x, Prepared b hv ht x → ∀ y, Prepared b hv ht y →
      inner ℂ (Heat x) (A (Heat y)) = inner ℂ (Heat x) (B (Heat y))) : A = B :=
  Recovery.Plane.Cone.Ray.ext_of_total (prepared_total b hv ht) (time_dense b hv ht hs) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Ray
end
