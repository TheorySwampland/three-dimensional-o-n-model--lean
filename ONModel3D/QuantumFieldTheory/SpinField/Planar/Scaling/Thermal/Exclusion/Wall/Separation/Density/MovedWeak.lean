module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.MovedScore

/-! Multiplying a weakly invisible reading by a translated sheet
decision preserves invisibility. The translations may oscillate in
a fixed bounded physical region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology BoundedContinuousFunction
open QFTInfra.LatticeMaximalCorrelation (shift translate)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {t : ℝ} {I : Type*} {g : Sheet h l j t I}
  {v : ι → Site} {x : Point 2} {W : ι → Reading}

private theorem weighted_loss {A B : Reading} (ha : Valid A) (hb : Valid B)
    {T : Reading} {c : ℝ} (ht : Measurable T) (hc : ∀ σ, ‖T σ‖ ≤ c) :
    loss vacuum (T*A) (T*B) ≤ c * loss vacuum A B := by
  have h₁ := (ha.int vacuum).mul_bdd ht.aestronglyMeasurable (c := c) (.of_forall hc)
  have h₂ := (hb.int vacuum).mul_bdd ht.aestronglyMeasurable (c := c) (.of_forall hc)
  unfold loss
  rw [← integral_const_mul,mul_comm T A,mul_comm T B]
  refine integral_mono (h₁.sub h₂).abs (((ha.gap hb).int _).const_mul _) fun σ => ?_
  change |A σ * T σ - B σ * T σ| ≤ c * |A σ - B σ|
  rw [← sub_mul,abs_mul,mul_comm c]
  exact mul_le_mul_of_nonneg_left (hc σ) (abs_nonneg _)

theorem weak_moved (g : Sheet h l j t I) (F : Decision I)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hw : WeakZero h l j W) (hm : ∀ i, Measurable (W i)) (hb : ∀ i σ, |W i σ| ≤ 1)
    {K : Set (Point 2)} (hK : IsCompact K) (hv : ∀ᶠ i in l, placement h j v i ∈ K) :
    WeakZero h l j (fun i => shift (v i) (g.score F i) * W i) := by
  intro G
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun U hU => ?_
  have hmem : K ∈ U.map (placement h j v) := Ultrafilter.mem_map.mpr (hv.filter_mono hU)
  obtain ⟨x,_,hx⟩ := hK.ultrafilter_le_nhds' _ hmem
  let T (i : ι) := G ∘ Window.normalized h (j i)
  let R (i : ι) := shift (v i) (g.score F i)
  let C := ‖G‖ + 1
  have hC : 0 < C := by unfold C; positivity
  have ht (i) : Measurable (T i) :=
    (G.continuous.comp ((lattice_scaled hS (probeUnit ν S p)).continuous _)).measurable
  have hc (i σ) : ‖T i σ‖ ≤ C :=
    (G.norm_coe_le_norm _).trans (le_add_of_nonneg_right zero_le_one)
  have hr (i) : Valid (R i) := shift_valid (g.valid hS F i) _
  have hy (i) : Integrable (T i * R i) vacuum := by
    rw [mul_comm]
    exact ((hr i).int _).mul_bdd (ht i).aestronglyMeasurable (c := C) (.of_forall (hc i))
  have hz : WeakZero h (U : Filter ι) j W := fun H => (hw H).mono_left hU
  suffices hg : Tendsto (fun i => ∫ σ, (T i * R i) σ * W i σ ∂vacuum)
      (U : Filter ι) (𝓝 0) by
    refine hg.congr fun i => integral_congr_ae (.of_forall fun σ => ?_)
    exact mul_assoc _ _ _
  refine hz.pair hS hm hb hy fun ε hε => ?_
  obtain ⟨H,hH⟩ := moved_score g F hν hS hj (φ := id) (w := v) (x := x)
    (tendsto_id.mono_left hU) hx (div_pos hε hC)
  refine ⟨G * follow x H.test,?_⟩
  filter_upwards [hH] with i hi
  have hf : Valid (follow x H.test ∘ Window.normalized h (j i)) :=
    ⟨((follow x H.test).continuous.comp
      ((lattice_scaled hS (probeUnit ν S p)).continuous _)).measurable,fun _ => H.bound _⟩
  exact (weighted_loss (hr i) hf (ht i) (hc i)).trans_lt ((lt_div_iff₀' hC).mp hi.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
