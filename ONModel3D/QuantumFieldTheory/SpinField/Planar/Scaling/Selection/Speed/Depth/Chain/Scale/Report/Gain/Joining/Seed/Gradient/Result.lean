module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Gradient.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Interior

/-! The full trial bound recovers the potential directly in a positive homogeneous letter law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (positive Hilbert)
open Meet.Restart
open Recovery.Letter (Word)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p : Letters A} {f : ∀ t, Word A t → ℝ} {M C₀ L₀ k : ℕ} {K c κ d D r E : ℝ}

/-- A growing family of integrated one-sided trials identifies every single-site derivative.
The derivative limit exists by the annulus estimate, and the trial identifies it in first moment. -/
theorem Trial.Whole.potential (h : Trial.Whole p f M C₀ L₀ K k c) (hc : 0 < c)
    (hp : Lower p κ) (hκ : 0 < κ) (hh : Homogeneous p) (hf : Decays p 2 d D f)
    (hd : 0 < d) (hs : Passage.Annular p r E) (hr : 0 < r) : Potential hh f := by
  intro i
  obtain ⟨m,hm⟩ := (StatisticalMechanics.eventually_subset_box {i}).exists
  have hi : i ∈ box m := hm (mem_singleton_self i)
  have hp' := positive hp hκ
  obtain ⟨X,hX⟩ := hs.limit hr hκ hp m
  have hw : Tendsto (fun N => Layer.difference p i (whole p N)) atTop
      (𝓝 (Layer.difference p i X)) :=
    (((Layer.difference p i).continuous.tendsto _).comp hX).congr
      fun N => inside_difference hp' hi N
  have ht : Tendsto (fun L : ℕ => 8*Seed.outer M C₀ L) atTop atTop :=
    tendsto_atTop_mono (fun L => (Seed.outer_ge M C₀ L).trans
      (Nat.le_mul_of_pos_left _ (by decide))) tendsto_id
  have he : Layer.difference p i X - gradient hh f i = 0 := by
    refine Seed.vanish ((hw.comp ht).sub (Seed.field_limit M C₀ hh hd hf hi))
      (Seed.rate M C₀ k K hc) ?_
    filter_upwards [eventually_ge_atTop (max L₀ m)] with L hL
    have h₁ := Seed.outer_ge M C₀ L
    have h₂ := Seed.second_room M C₀ L
    have ht' := h L (by omega) _ (Seed.first_room M C₀ L)
    have hi' := Critical.Cut.box_subset (by omega : m ≤ 2*Seed.outer M C₀ L) hi
    have hw' : 3*Seed.outer M C₀ L + 2*L + M*L^4 ≤ 8*Seed.outer M C₀ L := by omega
    exact Seed.derivative_bound hp' hh hw' ht' hi'
  rwa [← sub_eq_zero.mp he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
