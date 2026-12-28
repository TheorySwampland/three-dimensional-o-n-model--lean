module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Coarse.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Radius

/-! # The reverse estimate at a variable pair of widths -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Coarse

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets
open scoped Topology

variable {ν : Grid.Law}

/-- Choose the reverse exponent before fixing the mesh and depth. Its
large-radius condition follows from the minimal allowed net spacing. -/
theorem varying_root (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ γ c : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < c ∧
      ∀ {α κ : ℝ}, Parameters α κ → ∀ {k : ℕ} (hk : 4 ≤ (k:ℝ)) (d : ℝ),
      ∀ {A K a D q : ℝ}, 0 < A → 2040 ≤ K → 0 < a → 0 ≤ D →
      Estimates ν (Grid.Window.standard k hk) k d α κ A K a D q →
      VaryRoot ν (Grid.gaussian ν k hk d) α κ A K γ (Heat.rate γ c a)
        (Nets.price k (Grid.Window.standard k hk) D) (comparisonPower q) := by
  obtain ⟨γ,c,C,hγ,hγ',hc,hC,hr⟩ := reverseMoment_of_twist hν ht
  refine ⟨γ,c,hγ,hγ',hc,?_⟩
  intro α κ hp k hk d A K a D q hA hK ha hD herr
  let W := Grid.Window.standard k hk
  obtain ⟨τ,hτ,ht⟩ := herr
  obtain ⟨R,hR⟩ := eventually_atTop.mp hr
  have hw := Heat.eventually_weights (comparisonPrice k W D) (comparisonPower q)
    hγ hγ' hc hC.le ha
  obtain ⟨σ,hσ,hweights⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((depth_tends hA).eventually hw)
  refine ⟨min τ σ,lt_min hτ hσ,?_⟩
  filter_upwards [hp.length.eventually_ge_atTop (8*k), hp.length.eventually_ge_atTop R, ht]
    with m hm hmR he n g hadj hl hu p
  change 8*(k:ℝ) ≤ length (reportScale α κ) m at hm
  obtain ⟨h₁,h₂⟩ := lengths hadj hl
  have hn : 4*k ≤ length g n := by linarith only [hm,h₂]
  have hm' : 4*k ≤ length g m := by linarith only [hm,h₁,hk]
  have hM := depth_one hA.le hadj.fine (hadj.decrease.trans hadj.coarse)
  have hsup := support_le (by linarith only [hK] : 102 ≤ K) hM
    (by linarith only [hm',hk])
  have hreach : R ≤ 2 * reportRadius g K A m :=
    Nat.cast_le.mp (hmR.trans (h₁.trans hsup))
  have hr' : 0 < 2 * reportRadius g K A m :=
    Nat.cast_pos.mp ((by linarith only [hm',hk] : 0 < length g m).trans_le hsup)
  obtain ⟨N,hk',hd,hs⟩ := scheduled_exists k hk d hadj hA.le hn hm'
  have hroom := hs.room hA.le hK
  obtain ⟨hx,hy,hz⟩ := he n g hl (le_min_iff.mp hu).1 N hk' hd hs hroom
  have hw' := hweights ⟨hadj.fine,(le_min_iff.mp hu).2⟩
  have hh := N.comparison W hν p hs hA.le hr' (by omega) hD
    (Grid.Window.standard_even k hk) (hR _ hreach) (by rw [hk']; exact hw') hx hy hz
  simpa only [Nets.price,Nets.reading,hk',hd,W,Grid.gaussian] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Coarse
end
