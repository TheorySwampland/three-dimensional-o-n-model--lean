module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Norm

/-! Three ordinary magnetic observables and their exact radial
readings. The third end is inverted at the unit sphere. The two
finite ends can be exchanged before any estimate is made. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ p : ℝ}
    {x y : Point 2} {r : Spacing}

open Insertion.Radial (Space BoundedOrbit Band)

namespace Table

variable {A : Table ι} {B : Table κ} {C : Table τ}
    {v : Space (magneticExtension K) Δ}

def triple (μ : FieldLaw 2) (Δ : ℝ) (r : Spacing) (A : Table ι) (B : Table κ)
    (C : Table τ) (x y : Point 2) : ℝ :=
  ∫ φ, (A.approx Δ r x).value φ * (B.approx Δ r y).value φ *
    ((C.approx Δ r 0).invert Δ).value φ ∂μ.toMeasure

theorem triple_comm (μ : FieldLaw 2) (Δ : ℝ) (r : Spacing) (A : Table ι) (B : Table κ)
    (C : Table τ) (x y : Point 2) : triple μ Δ r A B C x y = triple μ Δ r B A C y x := by
  refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  dsimp only
  rw [mul_comm ((A.approx Δ r x).value φ)]

/-- The letters outside the fixed separating sphere, transported to
its unit-ball chart before reflection. -/
def outer (Δ : ℝ) (r : Spacing) (B : Table κ) (C : Table τ) (x y : Point 2) : Table (κ × τ) :=
  ((B.approx Δ r y).join ((C.approx Δ r 0).invert Δ)).center Δ enlarge x

/-- Replace the first finite end by an exact dimension-three state. -/
def finite (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (r : Spacing)
    (v : Space G Δ) (B : Table κ) (C : Table τ) (x y : Point 2) : ℝ :=
  ⟪vector G Δ ((outer Δ r B C x y).invert Δ), enlarge.val ^ (3 : ℝ) • v⟫_ℝ

/-- Replace the end at infinity by an exact state. -/
def infinity (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (r : Spacing)
    (A : Table ι) (B : Table κ) (v : Space G Δ) (x y : Point 2) : ℝ :=
  ⟪v, vector G Δ ((A.approx Δ r x).join (B.approx Δ r y))⟫_ℝ

theorem triple_finite (hw : WardMoments μ) (hl : ConformalLaw μ Δ)
    (hm : RepresentsCompactMoments μ K)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ)) (ha : A.valid)
    (hb : B.valid) (hd : C.valid) (hr : r.val ≤ 1/32) (h : Separated x y) :
    triple μ Δ r A B C x y =
      ⟪vector (magneticExtension K) Δ ((outer Δ r B C x y).invert Δ),
        vector (magneticExtension K) Δ ((A.approx Δ r x).center Δ enlarge x)⟫_ℝ := by
  have ho : (outer Δ r B C x y).InRegion exterior := hb.outer hd Δ hr h
  have hi : ((A.approx Δ r x).center Δ enlarge x).valid := by
    rw [center_approx]
    exact ha.origin Δ (r := width enlarge r) (enlarge_le hr)
  rw [gram hw hm hc (ho.exterior_valid Δ) hi, invert_twice ho.exterior_good]
  simp_rw [← value_join]
  rw [outer, ← center_join, center]
  have ha' := (ha.punctured Δ r x).compact
  have hb' := (hb.punctured Δ r y).compact
  have hd' := (hd.infinity Δ (small_le hr)).compact
  rw [expectation_place hw hl ((hb'.join hd').join ha')]
  refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  simp only [value_join]
  ring

theorem triple_infinity (hw : WardMoments μ) (hm : RepresentsCompactMoments μ K)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ)) (hd : C.valid)
    (hr : r.val ≤ 1) (hab : ((A.approx Δ r x).join (B.approx Δ r y)).valid) :
    triple μ Δ r A B C x y = infinity (magneticExtension K) Δ r A B
      (vector (magneticExtension K) Δ (C.approx Δ r 0)) x y := by
  rw [infinity, gram hw hm hc (hd.origin Δ hr) hab]
  refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  simp only [value_join]
  rw [mul_comm]

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
