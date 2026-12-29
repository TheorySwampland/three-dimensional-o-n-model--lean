module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Part

/-! A signed angular test dominated by the vacuum has a magnetic
weak projection. Both signs of the test are used. A nonzero charged
part would have positive pairing with its ground state for both signs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open Selection.Threshold (Fiber)
open Detection.Positive.Cross (Space)
open Detection.Positive.Cross renaming Frame → PhysicalFrame
open Detection.Positive.Cross.Block (project_wave project_sub norm_limit)
open Detection.Mixing (Projection PositivePlane Order)

variable {ι : Type*} {P : Fiber} {l : Filter ι} {C : PhysicalFrame P l}
    {Ω y : P.E} {V W : ι → Space} {B : ℝ}

theorem magnetic_of_order (hΩ : Ω ∈ P.magnetic)
    (hp : Ω+y ∈ P.positive) (hm : Ω-y ∈ P.positive) : y ∈ P.magnetic := by
  apply P.mem_magnetic.mpr
  intro χ
  have ho := P.mem_magnetic.mp hΩ χ
  by_contra hy
  have h₁ := P.strict χ _ hp (by rwa [map_add,ho,zero_add])
  have h₂ := P.strict χ _ hm (by rwa [map_sub,ho,zero_sub,neg_ne_zero])
  rw [map_add,ho,zero_add] at h₁
  rw [map_sub,ho,zero_sub,inner_neg_left] at h₂
  exact h₁.not_ge (neg_pos.mp h₂).le

theorem magnetic_projection [l.NeBot] (hc : PositivePlane C) (ho : ∀ χ, Order P χ)
    (hΩ : Ω ∈ P.magnetic) (hv : Tendsto (fun i => dist (V i) (C.lift i Ω)) l (𝓝 0))
    (hw : Projection C W y) (hb : ∀ᶠ i in l, ‖W i‖ ≤ B)
    (hd : ∀ᶠ i in l, ∀ᵐ σ ∂vacuum, |W i σ| ≤ V i σ) : y ∈ P.magnetic := by
  by_cases h : Nonempty P.Charge
  · obtain ⟨χ⟩ := h
    have hn := (norm_limit hv).eventually_le_const (lt_add_one _)
    have he : Projection C (fun i => V i + W i) (Ω+y) := by
      intro z
      simp only [inner_add_left]
      exact (project_wave hv z).add (hw z)
    apply magnetic_of_order hΩ
    · apply Detection.Positive.Disk.Cone.positive hc (ho χ) he (B := ‖Ω‖+1+B)
      · exact (hn.and hb).mono fun i hi => (norm_add_le ..).trans (add_le_add hi.1 hi.2)
      filter_upwards [hd] with i hi
      filter_upwards [hi,Lp.coeFn_add (V i) (W i)] with σ hσ hσ'
      rw [hσ',Pi.add_apply]
      exact neg_le_iff_add_nonneg'.mp (abs_le.mp hσ).1
    apply Detection.Positive.Disk.Cone.positive hc (ho χ) (project_sub (project_wave hv) hw) (B := ‖Ω‖+1+B)
    · exact (hn.and hb).mono fun i hi => (norm_sub_le ..).trans (add_le_add hi.1 hi.2)
    filter_upwards [hd] with i hi
    filter_upwards [hi,Lp.coeFn_sub (V i) (W i)] with σ hσ hσ'
    rw [hσ',Pi.sub_apply]
    exact sub_nonneg.mpr (abs_le.mp hσ).2
  exact P.mem_magnetic.mpr fun χ => (h ⟨χ⟩).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
