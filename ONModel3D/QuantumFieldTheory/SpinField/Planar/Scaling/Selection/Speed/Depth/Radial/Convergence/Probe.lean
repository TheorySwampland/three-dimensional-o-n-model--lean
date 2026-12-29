module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Convergence.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Recurrent
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Convergence

open Asymptotics Critical Filter MeasureTheory NonGaussian UniqueCFT.Rigidity
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {H : ℝ → ℝ} {s₀ ℓ β : ℝ}

theorem full
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (ht : Tendsto (fun n => law ν S (probeUnit ν S p) (mesh s₀ ℓ n)) atTop (𝓝 Q)) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  have := OrderedPhase.fieldLaw_t2Space 2
  have he (P : FieldLaw 2) (hP : P ∈ clusterLaws ν S p) : P = Q := by
    have := recurrent hν hS hp hP hℓ hβ hH hv s₀
    exact tendsto_nhds_unique (ht.mono_left (show visit ν S p P s₀ ℓ ≤ atTop from inf_le_left))
      (tendsto_iff_comap.mpr inf_le_right) |>.symm
  have hs : (clusterLaws ν S p).Subsingleton :=
    fun P hP R hR => (he P hP).trans (he R hR).symm
  exact ⟨full_of_subsingleton hν hS hp hs hQ,hs.eq_singleton_of_mem hQ⟩

variable {E B : Type*} [NormedAddCommGroup E] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {G : B → B →L[ℝ] B →L[ℝ] ℝ} {f : B → B}
    {Z : ℕ → E} {z : E}

/-- Recover the full field law using the measured cost for the
analytic drift and the original speed only for coarse control. -/
theorem probe
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (h : Relative G f) (hf : AnalyticAt ℝ f 0)
    (hread : Tendsto Z (visit ν S p Q s₀ ℓ) (𝓝 z))
    (hident : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → Tendsto (Z ∘ a) atTop (𝓝 z) →
      Tendsto (fun j => law ν S (probeUnit ν S p) (mesh s₀ ℓ (a j))) atTop (𝓝 Q))
    (hchart : ∀ k : ℕ, 0 < k →
      let l := visit ν S p Q s₀ ℓ
      let u := cost H β s₀ ℓ
      ∃ (w : ℕ → ℝ) (x : ℕ → B), (∀ n, 0 ≤ w n) ∧ w =O[l] u ∧
        (fun n => Z (n+1) - Z n) =O[l] w ∧
        ∃ c > (0 : ℝ), ∃ b ≥ (0 : ℝ), Drift l x w (fun n => u n ^ k) f c b) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  have := recurrent hν hS hp hQ hℓ hβ hH hv s₀
  have := probe_visit_countablyGenerated hν hS hp (vanishing_mesh s₀ hℓ) Q
  obtain ⟨a,ha,_⟩ := exists_seq_forall_of_frequently
    (Eventually.frequently (Eventually.of_forall (f := visit ν S p Q s₀ ℓ) fun _ => trivial))
  obtain ⟨ha',haY⟩ := tendsto_inf.mp ha
  have hu (n : ℕ) : 0 < cost H β s₀ ℓ n :=
    add_pos_of_nonneg_of_pos (hH.nonneg _) (error_pos _ _)
  apply full hν hS hp hQ hℓ hβ hH hv (s₀ := s₀)
  refine analytic (E := E) hu (hH.tendsto_cost _ hℓ hβ) (hH.summable_cost_sq _ hℓ hβ)
    h hf ⟨a,ha',tendsto_comap_iff.mp haY⟩ ?_
  intro k hk
  obtain ⟨w,x,hw,hupper,hjump,hdrift⟩ := hchart k hk
  exact ⟨Z,z,w,x,hw,hread,hident,hupper,hjump,hdrift⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Convergence
end
