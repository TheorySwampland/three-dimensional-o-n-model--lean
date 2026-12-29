module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh.Recording

/-! Two physical roots at a fixed real mesh width. Their ordered
signals and all velocity coordinates converge jointly along the
original realization after one common conversion of field units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation Stress
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Shear.Net.Law
open scoped Topology

variable {ν : Grid.Law} {μ : FieldLaw 2} {S : LatticeFamily} {z : Spacing → Spacing}
    {e : ℕ → Spacing} {ℓ : ℕ → ℝ} {a : Spacing} {c Δ M : ℝ}
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))

private def empty : Response.Test where
  left := 0
  right := 0
  stream := 0
  speed := 0
  compact_left := HasCompactSupport.zero
  compact_right := HasCompactSupport.zero
  compact_stream := HasCompactSupport.zero
  apart := by simp
  inner := by simp
  outer := by simp

theorem joint (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atTop (fun j => law ν S z (e j)) μ)
    (he : Vanishing e) (hn : ∀ᶠ j in atTop, 4 ≤ ℓ j)
    (hℓ : ∀ᶠ j in atTop, (e j).val * ℓ j = a.val)
    (hc : Tendsto (fun j => conversion ν z (e j) (ℓ j)) atTop (𝓝 (c * a.val^(Δ-3))))
    (hg : 4 ≤ (k:ℝ)) (hM : 1 ≤ M)
    {v : ℕ → Bool → Site} {x : Bool → Point 2}
    (hv : ∀ b, Tendsto (fun j => position (e j) (v j b)) atTop (𝓝 (x b)))
    (t : Bool → Grid.Net.Public H) (w : Bool → Weight (Grid.Net.Index k M)) :
    Tendsto (fun j => discrete ν (fun b => Grid.Net.table W ν H k (ℓ j) M (t b))
      M w (v j)) atTop (𝓝 (continuum μ
        (fun b => Sensor.table (Limit.window W c) H k hk M Δ a (x b) (t b)) M w)) := by

  let T := fun j b => Grid.Net.table W ν H k (ℓ j) M (t b)
  let U := fun b => Sensor.table (Limit.window W c) H k hk M Δ a (x b) (t b)
  let X := fun j b => cellTests W H k hk M a (t b) empty ν z (e j) (ℓ j) (v j b)
  let Y := fun b => Limit.tests W H k hk M Δ a (t b) empty c (x b)
  have ht (b) (i) : Limit.Motion (fun j => X j b i) (Y b i) :=
    tests_motion W H k hk a (t b) empty he hℓ hc (hv b) i
  obtain ⟨p,q,hp,hq,hr⟩ := (recording hν hS hl (X := X) (Y := Y) ht).exists_laws
  have hh : Limit.Recording ν μ (fun j => spin (T j) z (e j) empty (v j)) (ordinary U empty) := by
    refine ⟨p,q,hp,?_,?_⟩
    · have ha (b) : Limit.vector Limit.color (Y b) = Limit.field (U b) empty :=
        Limit.tests_eq W H k hk M Δ a (t b) empty c (x b)
      simp_rw [ha] at hq
      exact hq
    filter_upwards [hr,hn,hℓ] with j hj hj' hj''
    have ha (b) (σ) : Limit.vector Limit.color (X j b) ((z (e j)).val • S (e j) σ) =
        Limit.spin (T j b) z (e j) empty (v j b) σ :=
      cellTests_eq W H k hk a (t b) empty hS hg hM hj' hj'' (v j b) σ
    simp_rw [ha] at hj
    exact hj
  exact Report.limit hν hh (fun _ _ => rfl) (fun _ _ => rfl) M w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh
end
