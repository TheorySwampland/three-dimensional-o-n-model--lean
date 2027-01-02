module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Convolution

/-! An arm germ with separate bridge and Gram times has the mixed formal coefficient. Both changes of origin are valid uniformly over arm lengths and Taylor degrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock

open Filter Finset Meet Network Selection.Path Selection.Path.Series
open Selection.Path.Move
open scoped Topology

namespace Schedule

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Flow.Wide)
    (T : Schedule F)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : FormalMultilinearSeries ℝ T.Input (Ladder κ)}
    {g : FormalMultilinearSeries ℝ T.Input (Dual κ)}

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

theorem reading (hp : F.Paid N F.bound)
    (ha : HasFPowerSeriesAt (T.chart o u) a (T.base o u))
    (hg : HasFPowerSeriesAt (T.inverse o u) g (T.base o u)) :
    ∃ W ∈ 𝓝 (T.base o u),
      ∀ (H Q : Family ℕ X T.Input) (s : ℕ), origin (H s) ∈ W → origin (Q s) ∈ W →
      ∀ (n j : ℕ) (θ : X → ℤ → Table.Map F.Tone),
      (∀ z d, (H s).partialSum (n+1) z d = θ z (-(d.val:ℤ))) →
      (∀ z d, (Q s).partialSum (n+1) z d = θ z (-((((j+1)*F.long+d.val:ℕ):ℤ)))) →
      ∀ i ≤ n, ∀ x b c, jetValue (arm B u j b c ∘ θ) i x =
        armRead j b c (Series.product (multiply B) (atTable a (T.base o u) H)
          (atTable g (T.base o u) Q) s i (fun _ => x)) := by
  obtain ⟨W,hW,hm⟩ := T.match_arm B u hp
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp hW
  obtain ⟨U,hU,he⟩ := eventually_iff_exists_mem.mp ((tests (X := X) ha).and (tests (X := X) hg))
  refine ⟨V ∩ U,inter_mem (ho.mem_nhds hv) hU,?_⟩
  intro H Q s h₁ h₂ n j θ hx hy i hi x b c
  have hA := (he _ h₁.2).1 (H s) rfl n
  have hG := (he _ h₂.2).2 (Q s) rfl n
  let M := fun z => T.chart o u ((H s).partialSum (n+1) z)
  let D := fun z => T.inverse o u ((Q s).partialSum (n+1) z)
  have hv₀ (R : FormalMultilinearSeries ℝ X T.Input) (hr : origin R ∈ V) :
      ∀ᶠ z in 𝓝 0, R.partialSum (n+1) z ∈ W := by
    apply (polynomial R (n+1)).continuousAt.tendsto.eventually_mem
    rw [partialSum_zero]
    exact mem_of_superset (ho.mem_nhds hr) hV
  have heq : arm B u j b c ∘ θ =ᶠ[𝓝 0] fun z => armRead j b c (multiply B (M z) (D z)) := by
    filter_upwards [hv₀ _ h₁.1,hv₀ _ h₂.1] with z hz ht
    exact (hm _ hz _ ht j (θ z) (hx z) (hy z) b c).symm
  rw [← Reconcile.Projection.coeff_jet,Reconcile.Projection.jet_congr heq,
    Reconcile.Projection.coeff_jet,Series.diag,map_sum]
  exact convolution B hA hG _ hi x

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock
end
