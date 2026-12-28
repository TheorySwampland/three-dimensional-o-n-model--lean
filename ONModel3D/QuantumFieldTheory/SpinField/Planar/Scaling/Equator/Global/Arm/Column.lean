module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Realization

/-! A finite collection of separated limiting tests at each accuracy
determines the result on the entire realizing column. The mesh
threshold can depend on the accuracy and on the realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse


variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {K : Set X}
    {S : Finset Sweep.Site → ℝ} {b : ℝ} {f : ℝ → ℝ}

def Determined (Y : ℝ → X) (K : Set X) (f : ℝ → ℝ) : Prop :=
  ∃ a : X → ℝ, StripReading Y K f a

theorem of_tests (hy : Trajectory Y K)
    (h : ∀ P ∈ K, ∀ ε > (0:ℝ), ∃ q : ℝ, ∀ t : ℕ → ℝ,
      Tendsto t atTop atTop → Tendsto (Y ∘ t) atTop (𝓝 P) →
      ∀ᶠ j in atTop, dist (f (t j)) q ≤ ε) :
    Determined Y K f := by
  classical
  have exists_limit (P : X) (hP : P ∈ K) : ∃ a : ℝ, ∀ t : ℕ → ℝ,
      Tendsto t atTop atTop → Tendsto (Y ∘ t) atTop (𝓝 P) →
      Tendsto (f ∘ t) atTop (𝓝 a) := by
    obtain ⟨s,hs,hl⟩ := (hy.mem P).mp hP
    have ha : CauchySeq (f ∘ s) := by
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨q,hq⟩ := h P hP (ε/3) (by positivity)
      obtain ⟨N,hN⟩ := eventually_atTop.mp (hq s hs hl)
      refine ⟨N,fun n hn m hm => ?_⟩
      exact (dist_triangle_right _ _ q).trans_lt
        (by simp only [Function.comp_apply]; linarith only [hε,hN n hn,hN m hm])
    obtain ⟨a,hm⟩ := cauchySeq_tendsto_of_complete ha
    refine ⟨a,fun t ht hv => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
    obtain ⟨q,hq⟩ := h P hP (ε/3) (by positivity)
    have he : dist a q ≤ ε/3 := le_of_tendsto (hm.dist tendsto_const_nhds) (hq s hs hl)
    filter_upwards [hq t ht hv] with j hj
    exact (dist_triangle_right _ _ q).trans_lt (by simp only [Function.comp_apply]; linarith only [he,hε,hj])
  choose! a ha using exists_limit
  exact ⟨a,ha⟩

theorem of_approximation (hy : Trajectory Y K)
    (h : ∀ ε > (0:ℝ), ∃ g : ℝ → ℝ, Determined Y K g ∧
      ∀ᶠ t in atTop, |f t - g t| ≤ ε) : Determined Y K f := by
  apply of_tests hy
  intro P hP ε hε
  obtain ⟨g,⟨a,ha⟩,hg⟩ := h _ (half_pos hε)
  refine ⟨a P,fun t ht hl => ?_⟩
  filter_upwards [ht.eventually hg,Metric.tendsto_nhds.mp (ha P hP t ht hl) _
    (half_pos hε)] with j hj he
  rw [← Real.dist_eq] at hj
  exact (dist_triangle _ (g (t j)) _).trans ((add_le_add hj he.le).trans_eq (add_halves ε))

theorem arms (hy : Trajectory Y K) (hs : StripEntropy S b) (ha : Sublinear S)
    (h : ∀ v w, 0 < v → 0 < w → Determined Y K (joint S v w)) (v : ℝ) (hv : 0 < v) :
    Determined Y K (Tube.arm S v) := by
  apply of_approximation hy
  intro ε hε
  obtain ⟨w,hw,hb⟩ := ha.approximate (V := v) hs hε
  exact ⟨_,h v w hv hw,hb.mono fun _ ht => (ht v ⟨hv.le,le_rfl⟩).le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm
end
