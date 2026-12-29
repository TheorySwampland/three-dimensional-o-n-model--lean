module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Center

/-! Two lists of local readings on unrelated critical meshes.
A common bounded approximation is chosen before either list is
translated. The observation sites need only converge in physical units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open scoped Topology

variable {I : Type} [Fintype I] [DecidableEq I]
    {ν : Bond.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i}
    {X : I → Point 2} {V W : I → ℕ → Observable}

def share (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (v : ℕ → ℕ) (hv : ∀ i, 0 < v i)
    (X : I → Point 2) (f g : (ℕ → I → Site) → ℕ → ℝ) : Prop :=
  ∃ c : ℝ, (∀ z, Centers u hu z X → Tendsto (f z) atTop (𝓝 c)) ∧
    (∀ z, Centers v hv z X → Tendsto (g z) atTop (𝓝 c))

def Joint (ν : Bond.State) (hS : IsRawField S) (p : RealTest)
    (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (v : ℕ → ℕ) (hv : ∀ i, 0 < v i) : Prop :=
  ∀ {I : Type} [Fintype I] (X : I → Point 2) (Y : I → Bond.Test), share u hu v hv X
    (fun z => scoreAt ν z (fun j => shade ν hS p u hu (Y j)))
    (fun z => scoreAt ν z (fun j => shade ν hS p v hv (Y j)))

omit [Fintype I] [DecidableEq I] in
theorem approximate_origin {f g : (ℕ → I → Site) → ℕ → ℝ} (hs : StrictMono u)
    (he : ∀ ε > (0:ℝ), ∃ c : ℝ,
      (∀ z, Centers u hu z X → ∀ᶠ i in atTop, |f z i - c| ≤ ε) ∧
      (∀ z, Centers v hv z X → ∀ᶠ i in atTop, |g z i - c| ≤ ε)) :
    share u hu v hv X f g := by
  let z := fun i => Collision.cell (reciprocal (u i) (hu i)) ∘ X
  have hz : Centers u hu z X := rounded_centers hs hu X
  have hc : CauchySeq (f z) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨c,hc,_⟩ := he _ (by positivity : (0:ℝ) < ε/3)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hc z hz)
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [Real.dist_eq]
    refine (abs_sub_le _ c _).trans_lt ?_
    rw [abs_sub_comm c]
    exact (add_le_add (hN i hi) (hN j hj)).trans_lt (by linarith)
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨c,?_,?_⟩
  · intro w hw
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨d,hd,_⟩ := he _ (by positivity : (0:ℝ) < ε/3)
    have hl := le_of_tendsto (hc.sub_const d).abs (hd z hz)
    filter_upwards [hd w hw] with i hi
    rw [Real.dist_eq]
    exact (abs_sub_le _ d _).trans_lt (by rw [abs_sub_comm d]; linarith only [hl,hi,hε])
  intro w hw
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d,hd,hd'⟩ := he _ (by positivity : (0:ℝ) < ε/3)
  have hl := le_of_tendsto (hc.sub_const d).abs (hd z hz)
  filter_upwards [hd' w hw] with i hi
  rw [Real.dist_eq]
  exact (abs_sub_le _ d _).trans_lt (by rw [abs_sub_comm d]; linarith only [hl,hi,hε])

theorem commonProduct (hν : IsFreeBoundaryState betaChi ν) (hs : StrictMono u) (ht : StrictMono v)
    (hj : Joint ν hS p u hu v hv)
    (hi : Function.Injective X)
    (hf : ∀ a > (0:ℝ), ∀ j, ∀ᶠ i in atTop, Local ⌊a * (u i : ℝ)⌋₊ (V j i))
    (hg : ∀ a > (0:ℝ), ∀ j, ∀ᶠ i in atTop, Local ⌊a * (v i : ℝ)⌋₊ (W j i))
    (hr : ∀ a > (0:ℝ), ∀ ε > (0:ℝ), ∀ j, ∃ F,
      Approx ν hS p u hu a (V j) ε F ∧ Approx ν hS p v hv a (W j) ε F) :
    share u hu v hv X (fun z => scoreAt ν z V) (fun z => scoreAt ν z W) := by
  obtain ⟨a,ha,hx⟩ := room hi
  obtain ⟨C,hC,hc⟩ := cost_inner Current.bounded_twist
  obtain ⟨B,hB,hb⟩ := budget hs.tendsto_atTop ha (hf a ha)
    (fun j => (hr a ha 1 one_pos j).imp fun _ h => h.1)
  obtain ⟨D,hD,hd⟩ := budget ht.tendsto_atTop ha (hg a ha)
    (fun j => (hr a ha 1 one_pos j).imp fun _ h => h.2)
  refine approximate_origin hs fun ε hε => ?_
  obtain ⟨e,he,h₁,h₂⟩ := ((show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin).and
    (((tendsto_replacementCost I C B).eventually_le_const (half_pos hε)).filter_mono nhdsWithin_le_nhds |>.and
      (((tendsto_replacementCost I C D).eventually_le_const (half_pos hε)).filter_mono nhdsWithin_le_nhds))).exists
  choose Y hy hy' using hr a ha e he
  obtain ⟨c,hU,hV⟩ := hj X Y
  refine ⟨c,fun z hz => ?_,fun z hz => ?_⟩
  · filter_upwards [hb.compare hν hs.tendsto_atTop ha hx hB he hC hc hz hy,
      Metric.tendsto_nhds.mp (hU z hz) _ (half_pos hε)] with i hi' hj'
    rw [Real.dist_eq] at hj'
    exact (abs_sub_le _ _ _).trans ((add_le_add (hi'.trans h₁) hj'.le).trans (add_halves ε).le)
  filter_upwards [hd.compare hν ht.tendsto_atTop ha hx hD he hC hc hz hy',
    Metric.tendsto_nhds.mp (hV z hz) _ (half_pos hε)] with i hi' hj'
  rw [Real.dist_eq] at hj'
  exact (abs_sub_le _ _ _).trans ((add_le_add (hi'.trans h₂) hj'.le).trans (add_halves ε).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
