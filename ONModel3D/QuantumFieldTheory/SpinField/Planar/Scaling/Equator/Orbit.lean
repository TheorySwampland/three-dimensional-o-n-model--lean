module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Continuity

/-! The normalized dilation flow on the magnetization cluster set, in
logarithmic time. A convergent shift of a realizing mesh preserves the
limit of every mixed moment, as well as the underlying weak limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ η : FieldLaw 2} {a b : ℕ → Spacing} {u : ℕ → Spacing} {r : Spacing}

open Selection.Speed (spacing)

theorem continuousOn_timeAct_joint (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) :
    ContinuousOn (Function.uncurry (timeAct p)) (Set.univ ×ˢ clusterLaws ν S p) := by
  have hd : Continuous spacing := (Real.continuous_exp.comp continuous_neg).subtype_mk _
  have hc : Continuous (fun x : ℝ × FieldLaw 2 => (spacing x.1, x.2)) :=
    (hd.comp continuous_fst).prodMk continuous_snd
  have hm : Set.MapsTo (fun x : ℝ × FieldLaw 2 => (spacing x.1, x.2))
      (Set.univ ×ˢ clusterLaws ν S p) (Set.univ ×ˢ clusterLaws ν S p) :=
    fun _ h => ⟨Set.mem_univ _, h.2⟩
  have ht := (continuousOn_act_joint hν hS hp).comp hc.continuousOn hm
  exact ht

theorem continuous_timeAct (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    Continuous (fun t => timeAct p t μ) := by
  have hc : Continuous (fun t : ℝ => (t, μ)) := continuous_id.prodMk continuous_const
  have hm : ∀ t : ℝ, (t, μ) ∈ Set.univ ×ˢ clusterLaws ν S p := fun _ => ⟨Set.mem_univ _, hμ⟩
  have ht := (continuousOn_timeAct_joint hν hS hp).comp_continuous hc hm
  exact ht

theorem continuousOn_mixedMoment_act (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) {n : ℕ} (f : Fin n → SpinTest 2) :
    ContinuousOn (fun x : Spacing × FieldLaw 2 => mixedMoment (act p x.1 x.2) f)
      (Set.univ ×ˢ clusterLaws ν S p) :=
  continuousOn_of_moving hν hS hp (F := fun r μ => mixedMoment (act p r μ) f)
    (fun r a => mixedMoment (law ν S (probeUnit ν S p) (Dilation.mesh r a)) f)
    (fun ha hl hu => ((moving_limit hν hS hp ha hl hu).2 n f).2.2)

variable {t s : ℕ → ℝ} {d : ℝ}

/-- A bounded time shift is allowed to vary along the chosen realization
and need only converge to the indicated shift. -/
theorem timeAct_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ht : Tendsto t atTop atTop)
    (hY : Tendsto (fun j => law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 μ))
    (hs : Tendsto s atTop (𝓝 d)) :
    HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (spacing (t j + s j)))
      (timeAct p d μ) ∧
    Tendsto (fun j => probeNorm ν S p (spacing (t j + s j)) / probeNorm ν S p (spacing (t j)))
      atTop (𝓝 (gain p (spacing d) μ)) := by
  have ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hs' : Continuous spacing := (Real.continuous_exp.comp continuous_neg).subtype_mk _
  have hu := (hs'.tendsto d).comp hs
  have he (j : ℕ) : spacing (t j + s j) = Dilation.mesh (spacing (s j)) (spacing (t j)) := by
    apply Subtype.ext
    simp only [spacing, Dilation.mesh, neg_add, Real.exp_add, mul_comm]
  simp_rw [he]
  exact ⟨moving_limit hν hS hp ha hY hu, (moving_mesh hν hS hp ha hY hu).2⟩

theorem tendsto_timeAct (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ht : Tendsto t atTop atTop)
    (hY : Tendsto (fun j => law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 μ))
    (hs : Tendsto s atTop (𝓝 d)) :
    Tendsto (fun j => law ν S (probeUnit ν S p) (spacing (t j + s j))) atTop (𝓝 (timeAct p d μ)) :=
  (timeAct_limit hν hS hp ht hY hs).1.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
end
