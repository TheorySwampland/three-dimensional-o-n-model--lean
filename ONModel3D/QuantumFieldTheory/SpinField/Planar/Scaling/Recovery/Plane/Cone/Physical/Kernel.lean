module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Open
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Action

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (Hilbert nested_le time)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "hV" => nested_le U hW
local notation "H" => Hilbert hν hV ht
local notation "τ" => time hν hV ht
local notation "L" => shift hν hW ht

set_option maxHeartbeats 900000 in
/-- A closed operator kernel containing the time evolution of local spatial
translates also contains the time evolution of every spatial translate. -/
theorem translate_kernel (X : H →L[ℂ] H) (x : H) (a : ℂ)
    (h : ∀ᶠ y in 𝓝 a, ∀ z : ℂ, 0 ≤ z.im → X (τ z (L y x)) = 0)
    (v z : ℂ) (hz : 0 ≤ z.im) : X (τ z (L v x)) = 0 := by
  have hh (s : ℝ) (hs : 0 < s) :
      X (τ z (L v (τ ((s : ℂ)*Complex.I) x))) = 0 := by
    let b := (s : ℂ)*Complex.I
    have hb : 0 ≤ b.im := by simpa [b] using hs.le
    apply ext_inner_left ℂ
    intro w
    let F := (innerSL ℂ w).comp (X.comp (τ z))
    change F (L v (τ b x)) = ⟪w,0⟫_ℂ
    rw [inner_zero_right]
    refine read_open hν hW ht hs x F a ?_ v
    filter_upwards [h] with y hy
    change ⟪w,X (τ z (L y (τ b x)))⟫_ℂ = 0
    have he : L y (τ b x) = τ b (L y x) :=
      DFunLike.congr_fun (shift_time hν hW ht y hb).eq x
    have he' : τ z (τ b (L y x)) = τ (z+b) (L y x) :=
      DFunLike.congr_fun (Light.Plane.time_add hν hV ht hz hb).symm (L y x)
    rw [he,he',hy (z+b) (add_nonneg hz hb),inner_zero_right]
  let F := X.comp ((τ z).comp (L v))
  have ht₁ : Tendsto (fun s : ℝ => F (τ ((s : ℂ)*Complex.I) x))
      (𝓝[>] (0 : ℝ)) (𝓝 (F x)) :=
    (F.continuous.tendsto x).comp (Ray.time_limit hν hV ht x)
  have ht₀ : Tendsto (fun s : ℝ => F (τ ((s : ℂ)*Complex.I) x))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hh s hs).symm
  exact tendsto_nhds_unique ht₁ ht₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical
end
