module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Sweep.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Branch

/-!
# A pair of magnetic sites inside the contour

The half-width is chosen after the annular radius. Both endpoints lie
in the region where the cutoff equals one. The last insertion remains
outside, and all three points are separated from the integration shell.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_vanishing)
open Shell.Visitor (Schedule physical width Compatible)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {m : ℕ} {u t : ℝ} {q : Fin 3 × Fin 3}

namespace Sweep

open Visitor (unitShell)
open Visitor.Global (window)
open WardFlux.Single (Killing)

variable {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {σ : Fin 2 → ι} {κ τ : Fin 3 × Fin 3 → ι} {y : ι} {A : Point 2 → Tensor}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ} {r δ : ℝ}

open Insertion.Radial (Index color dir)
open Multiple.Expansion.Compact (side sites_limit coefficient_limit)

def leg (δ : ℝ) (i : Index) : Point 2 := (Real.sqrt 2 * δ) • dir i

theorem positions_eq (δ : ℝ) (i : Index) :
    positions δ i = ![leg δ i, -(leg δ i), axis 2] := by
  simp only [positions, Shell.Visitor.points, leg, zero_add, zero_sub]
  rfl

theorem placement_limit (hn : Tendsto n atTop atTop) (hδ : 0 < δ) (i : Index) :
    Tendsto (fun j => position (mesh (n j)) ∘
      placement (n j) (width δ (mesh (n j))) i) atTop (𝓝 (positions δ i)) := by
  have ho : Tendsto (fun j => position (mesh (n j)) ∘ ![remote (n j)]) atTop
      (𝓝 (![axis 2] : Config 2 1)) := by
    refine tendsto_pi_nhds.mpr fun a => ?_
    fin_cases a
    exact remote_limit hn
  have hh := sites_limit (mesh_vanishing.comp hn) (by positivity : 0 < Real.sqrt 2 * δ)
    (o := fun j => ![remote (n j)]) ho i
  rw [side, mul_div_cancel_left₀ _ (by positivity : Real.sqrt 2 ≠ 0)] at hh
  exact hh

theorem coeff_limit (hn : Tendsto n atTop atTop) (hδ : 0 < δ) (Δ B : ℝ)
    (q : Face) (i : Index) :
    Tendsto (fun j => coeff Δ B q (spread (mesh (n j)) (width δ (mesh (n j)))).val i)
      atTop (𝓝 (coeff Δ B q δ i)) := by
  have hh := coefficient_limit (mesh_vanishing.comp hn) (by positivity : 0 < Real.sqrt 2 * δ)
    Δ B (Insertion.pair q) i
  rw [side, mul_div_cancel_left₀ _ (by positivity : Real.sqrt 2 ≠ 0)] at hh
  exact hh

structure Inside (r δ : ℝ) (i : Index) : Prop where
  distinct : Function.Injective (positions δ i)
  plus : radius (leg δ i) < r
  minus : radius (-(leg δ i)) < r
  clear : ∀ u ∈ unitShell, Function.Injective (Fin.cons (r • u) (positions δ i))

theorem inside (hr : 0 < r) (hr' : r < 1/16) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i : Index, Inside r δ i := by
  have hi : Function.Injective (Fin.cons (0 : Point 2) ![axis 2]) := exterior_inj
  have hsmall := UniqueCFT.tendsto_pos_mul_zero (by positivity : 0 < Real.sqrt 2)
  filter_upwards [hsmall.eventually (Splitting.eventually_injective hi),
    hsmall.eventually (Ioo_mem_nhdsGT hr)] with δ hδ hh i
  have hd : Function.Injective (positions δ i) := hδ i.1 i.2.1
  have hp : radius (leg δ i) < r := by
    rw [leg, Insertion.Radial.radius_face hh.1]
    exact hh.2
  have hm : radius (-(leg δ i)) < r := by rwa [Geometry.radius_neg]
  refine ⟨hd,hp,hm, fun u hu => Fin.cons_injective_iff.mpr ⟨?_,hd⟩⟩
  have h₀ : r ≤ radius (r • u) := by
    rw [Geometry.radius_smul hr.le]
    exact le_mul_of_one_le_right hr.le hu.1
  have h₁ : radius (r • u) ≤ 2 * r := by
    rw [Geometry.radius_smul hr.le, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hu.2 hr.le
  rw [positions_eq]
  rintro ⟨j,he⟩
  fin_cases j
  · rw [← (show leg δ i = r • u from he)] at h₀
    exact hp.not_ge h₀
  · rw [← (show -(leg δ i) = r • u from he)] at h₀
    exact hm.not_ge h₀
  have he' : (axis 2 : Point 2) = r • u := he
  rw [← he'] at h₁
  have ha : 1 ≤ 2 * r := (Visitor.axis_norm 2).symm.le.trans
    ((Scaling.Collision.norm_le_radius _).trans h₁)
  linarith only [ha,hr']

end Sweep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end
