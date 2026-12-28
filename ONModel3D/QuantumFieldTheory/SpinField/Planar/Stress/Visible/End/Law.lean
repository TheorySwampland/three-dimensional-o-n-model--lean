module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Triple

/-! The magnetic inputs and finite-band representation used in
the exchange estimate. All ordinary moments and the conformal law
refer to the same scaling-limit measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ : Type} [Fintype ι] [Fintype κ] {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

open Insertion.Radial (Space BoundedOrbit Band)

structure MagneticLaw (μ : FieldLaw 2) (K : Kernel 2) (Δ : ℝ) : Prop where
  moments : WardMoments μ
  law : ConformalLaw μ Δ
  represents : RepresentsCompactMoments μ K
  conformal : (magneticExtension K).IsConformal (fun _ => Δ)
  orbit : BoundedOrbit (magneticExtension K) Δ

namespace Table

structure Represents (A : Table ι) (G : ScalarStressKernel 2 (Fin 2)) (Δ p : ℝ)
    (v : Space G Δ) : Prop where
  valid : A.valid
  mode : Mode G Δ 3 v
  band : vector G Δ A - v ∈ (Band G Δ p)ᗮ

variable {A : Table ι} {B : Table κ} {p : ℝ} {v : Space (magneticExtension K) Δ}
    {r : Spacing} {x y : Point 2}

theorem Represents.normFour (ha : A.Represents (magneticExtension K) Δ p v)
    (hl : MagneticLaw μ K Δ) (r : Spacing) (x : Point 2) :
    Table.normFour μ (A.approx Δ r x) = r.val ^ (-3 : ℝ) * Table.normFour μ A :=
  normFour_approx hl.moments hl.law ha.valid.good.compact r x

theorem Represents.radial (ha : A.Represents (magneticExtension K) Δ p v)
    (hl : MagneticLaw μ K Δ) (hp : 0 ≤ p) (hr : r.val ≤ 1) :
    ‖vector (magneticExtension K) Δ (A.approx Δ r 0) - v‖ ≤
      r.val ^ (p-3) * ‖vector (magneticExtension K) Δ A - v‖ :=
  radial_error hl.conformal hl.orbit ha.valid hr hp ha.mode ha.band

theorem Represents.centered (ha : A.Represents (magneticExtension K) Δ p v)
    (hl : MagneticLaw μ K Δ) (hp : 0 ≤ p) (hr : r.val ≤ 1/32) (x : Point 2) :
    ‖vector (magneticExtension K) Δ ((A.approx Δ r x).center Δ enlarge x) -
      enlarge.val ^ (3 : ℝ) • v‖ ≤
      r.val ^ (p-3) * (enlarge.val ^ p * ‖vector (magneticExtension K) Δ A - v‖) :=
  centered_error hl.conformal hl.orbit ha.valid (enlarge_le hr) hp ha.mode ha.band x

theorem inner_pair_norm (hl : MagneticLaw μ K Δ) (ha : A.valid) (hb : B.valid)
    (hab : ((A.approx Δ r x).join (B.approx Δ r y)).valid) :
    ‖vector (magneticExtension K) Δ ((A.approx Δ r x).join (B.approx Δ r y))‖ ≤
      (r.val ^ (-3 : ℝ) * normFour μ A) * (r.val ^ (-3 : ℝ) * normFour μ B) := by
  have h := radial_join hl.moments hl.law hl.represents hl.conformal hab
  rw [normFour_approx hl.moments hl.law ha.good.compact,
    normFour_approx hl.moments hl.law hb.good.compact] at h
  exact h

theorem outer_pair_norm (hl : MagneticLaw μ K Δ) (ha : A.valid) (hb : B.valid)
    (hr : r.val ≤ 1/32) (h : Separated x y) :
    ‖vector (magneticExtension K) Δ ((outer Δ r A B x y).invert Δ)‖ ≤
      (r.val ^ (-3 : ℝ) * normFour μ A) * (r.val ^ (-3 : ℝ) * normFour μ B) := by
  have ho : (outer Δ r A B x y).InRegion exterior := ha.outer hb Δ hr h
  have hs := radial_sq hl.moments hl.law hl.represents hl.conformal (ho.exterior_valid Δ)
  rw [square_invert hl.moments hl.law ho.exterior_good, outer, center_join] at hs
  have ht := hs.trans (square_join hl.moments _ _)
  have hm := le_of_sq_le_sq ht
    (mul_nonneg (normFour_nonneg _ _) (normFour_nonneg _ _))
  rw [center, center, normFour_place hl.moments hl.law (ha.punctured Δ r y).compact,
    normFour_place hl.moments hl.law (hb.infinity Δ (small_le hr)).compact,
    normFour_invert hl.moments hl.law (hb.origin Δ (small_le hr)).good,
    normFour_approx hl.moments hl.law ha.good.compact,
    normFour_approx hl.moments hl.law hb.good.compact] at hm
  rw [outer, center_join]
  exact hm

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
