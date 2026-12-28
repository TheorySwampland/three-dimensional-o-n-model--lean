module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Angle.Mass

/-! A compact orbit of the original support controls the angular
derivative and the undifferentiated integrand at once. Nonzero
points, distinctness and the radius bound persist on the orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open Insertion.Radial (Space plane plane_add plane_deriv plane_zero plane_mulVec planeFrame
  plane_orthogonal turn turn_state Good state)
variable {ι : Type} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {i j : Fin 3} {n : ℕ} {f : Fin n → RealTest} {a : Block} {A : Table ι}

def orbit (i j : Fin 3) (f : Fin n → RealTest) : Set (Config 2 n) :=
  (fun p : ℝ × Config 2 n => plane i j p.1 ∘ p.2) ''
    (Set.Icc (-1) 1 ×ˢ {z | ∀ k, z k ∈ tsupport ⇑(f k)})

theorem orbit_compact (hf : Valid f) (i j : Fin 3) : IsCompact (orbit i j f) := by
  have hK := isCompact_pi_infinite (s := fun k => tsupport ⇑(f k)) hf.compact
  refine (isCompact_Icc.prod hK).image ?_
  exact continuous_pi fun k =>
    (continuous_plane i j).comp (continuous_fst.prodMk ((continuous_apply k).comp continuous_snd))

theorem orbit_good (hf : Valid f) (hij : i ≠ j) {z : Config 2 n} (hz : z ∈ orbit i j f) :
    Good z := by
  obtain ⟨⟨t,y⟩, hy, rfl⟩ := hz
  exact (hf.good hy.2).plane hij t

private theorem point_in_orbit (hij : i ≠ j) {θ : ℝ} (hθ : θ ∈ Set.Icc (-1) 1)
    {z : Config 2 n} (hz : ∀ k, plane i j (-θ) (z k) ∈ tsupport ⇑(f k)) :
    z ∈ orbit i j f := by
  refine ⟨⟨θ,plane i j (-θ) ∘ z⟩, ⟨hθ,hz⟩, ?_⟩
  funext k
  simp only [Function.comp_apply, ← plane_add hij, add_neg_cancel, plane_zero]

theorem weight_in_orbit (hij : i ≠ j) {θ : ℝ} (hθ : θ ∈ Set.Icc (-1) 1)
    {z : Config 2 n} (hz : turnedWeight i j f θ z ≠ 0) : z ∈ orbit i j f :=
  point_in_orbit hij hθ fun k => subset_tsupport _
    (Function.mem_support.mpr (Finset.prod_ne_zero_iff.mp hz k (Finset.mem_univ _)))

theorem angle_in_orbit (hij : i ≠ j) {θ : ℝ} (hθ : θ ∈ Set.Icc (-1) 1)
    {z : Config 2 n} (hz : angleWeight i j f θ z ≠ 0) : z ∈ orbit i j f := by
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  exact point_in_orbit hij hθ fun l => angleLeg_support i j f k l (subset_tsupport _
    (Function.mem_support.mpr (Finset.prod_ne_zero_iff.mp hk l (Finset.mem_univ _))))

theorem orbit_continuous (hc : G.IsConformal (fun _ => Δ)) (hf : Valid f) (hij : i ≠ j)
    (l : Fin n → Fin 2) : ContinuousOn (state G Δ l) (orbit i j f) :=
  fun _ hz => (Insertion.Radial.state_smooth hc l
    (orbit_good hf hij hz)).continuousAt.continuousWithinAt

theorem orbit_integrable (hc : G.IsConformal (fun _ => Δ)) (hf : Valid f) (hij : i ≠ j)
    (l : Fin n → Fin 2) {w : Config 2 n → ℝ} (hw : Continuous w)
    (hs : ∀ z, w z ≠ 0 → z ∈ orbit i j f) :
    Integrable (fun z => w z • state G Δ l z) := by
  have hK := orbit_compact hf i j
  have hi := (hw.continuousOn.smul (orbit_continuous hc hf hij l)).integrableOn_compact (μ := volume) hK
  refine (hi.integrable_indicator hK.measurableSet).congr (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ orbit i j f
  · exact Set.indicator_of_mem hz _
  simp only [Set.indicator_of_notMem hz, not_ne_iff.mp (mt (hs z) hz), zero_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
