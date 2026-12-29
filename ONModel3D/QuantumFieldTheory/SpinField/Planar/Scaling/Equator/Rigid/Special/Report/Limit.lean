module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Pair

/-! The prior recording of two moving tables determines the
joint limit of their centred affine responses. The finite geometric
arrays have exactly the same layouts before and after the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation Stress
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Shear.Net.Law
open Stress.Shear.Net.Law.Limit (Data)
open scoped Topology

variable {I : Type} [Fintype I] {ν : Grid.Law} {μ : FieldLaw 2}
    {z : Spacing → Spacing} {T : ℕ → Bool → Grid.Table I}
    {U : Bool → Table I} {e : ℕ → Spacing} {u : Response.Test} {v : ℕ → Bool → Site}

private theorem swap_layout {D E : Grid.Table I} (h : D.root = E.root) (p : D.pos = E.pos)
    (ρ : ProbabilityMeasure (Data (Bool × I))) (b : Bool) (M : ℝ) (w : Weight I) :
    root ρ (branch b) D M w = root ρ (branch b) E M w := by
  rcases D with ⟨r,q,_,_⟩
  rcases E with ⟨r',q',_,_⟩
  dsimp only at h p
  subst r' q'
  rfl

theorem limit (hν : IsFreeBoundaryState betaChi ν)
    (h : Limit.Recording ν μ (fun j => spin (T j) z (e j) u (v j)) (ordinary U u))
    (hr : ∀ j b, (T j b).root = (U b).root)
    (hp : ∀ j b, (T j b).pos = (U b).pos)
    (M : ℝ) (w : Bool → Weight I) :
    Tendsto (fun j => discrete ν (T j) M w (v j)) atTop (𝓝 (continuum μ U M w)) := by
  obtain ⟨p,q,hj,hq,hp'⟩ := h.exists_laws
  obtain ⟨c,B,hc,hB,_,hh⟩ := hj.bounded
  have ht := covariance_tendsto hj (branch false) (branch true)
    (U false).layout (U true).layout M (w false) (w true)
  rw [ordinary_covariance hq] at ht
  refine ht.congr' ?_
  filter_upwards [hp',hh] with j hu hv
  have he (b) := swap_layout (D := T j b) (E := (U b).layout)
    (hr j b) (hp j b) (p j) b M (w b)
  rw [← spin_covariance hν hu hc hB hv]
  simp only [covariance,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
