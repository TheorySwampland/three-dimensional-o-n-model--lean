module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal

/-! The defect in the two opposite-sign pairings of a complex four-point
function. On positive windows the first-pair removal inequality supplies
its sign and positivity of the charged moment gives the upper bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Filter
open scoped Topology

/-- The two positive insertions are f and g, the two negative ones u and v. -/
def defect (μ : FieldLaw 2) (f g u v : RealTest) : ℝ :=
  (moment μ [f] [u]).re * (moment μ [g] [v]).re +
    (moment μ [f] [v]).re * (moment μ [g] [u]).re - (moment μ [f,g] [u,v]).re

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {f g u v : RealTest}

theorem tendsto_defect {ι : Type} {L : Filter ι} {X : ι → FieldLaw 2}
    (hl : HasFieldLimit L X μ) (f g u v : RealTest) :
    Tendsto (fun i => defect (X i) f g u v) L (𝓝 (defect μ f g u v)) := by
  have ht (p n : List RealTest) :
      Tendsto (fun i => (moment (X i) p n).re) L (𝓝 (moment μ p n).re) :=
    (Complex.continuous_re.tendsto _).comp (tendsto_moment hl p n)
  exact (((ht [f] [u]).mul (ht [g] [v])).add ((ht [f] [v]).mul (ht [g] [u]))).sub
    (ht [f,g] [u,v])

private theorem two_windows (hf : Window f) (hg : Window g) : Windows [f,g] := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> assumption

theorem Input.defect_nonneg (h : Input ν S z μ Δ) (hf : Window f) (hg : Window g)
    (hu : Window u) (hv : Window v) : 0 ≤ defect μ f g u v := by
  have hb := h.moment_remove hf (show Windows [g] by simpa [Windows] using hg)
    (two_windows hu hv)
  change (moment μ [f,g] [u,v]).re ≤ ∑ j : Fin 2,
    (moment μ [f] [[u,v].get j]).re * (moment μ [g] ([u,v].eraseIdx j.val)).re at hb
  rw [Fin.sum_univ_two] at hb
  exact sub_nonneg.mpr hb

theorem Input.defect_le (h : Input ν S z μ Δ) (hf : Window f) (hg : Window g)
    (hu : Window u) (hv : Window v) :
    defect μ f g u v ≤ (moment μ [f] [u]).re * (moment μ [g] [v]).re +
      (moment μ [f] [v]).re * (moment μ [g] [u]).re :=
  sub_le_self _ (h.moment_nonneg (two_windows hf hg) (two_windows hu hv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
end
