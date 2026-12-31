module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Window

/-! Assemble the actual probability laws, preserving the common
upper bound and the decay rate of the unscaled links. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical
open Critical
variable {I X : Type} [Fintype I] [MetricSpace X] {a : Schedule} {R : Mesh I X}
    {d τ : ℝ} {N : ℕ} {Q : FieldLaw 2} {M : SpinTest 2 → ℝ}
    {p : Seminorm ℝ (SpinTest 2)}

def tiltAt {n : ℕ} (W : Observation.Grid n I) (Q : FieldLaw 2) (b : Fin n → I → ℝ)
    (link : Fin n → Fin n → I → Field 2) (f : SpinTest 2) :=
  W.polynomial Q (fun i j => b i j + (∑ k, link i k j) f)

structure Fitted {n : ℕ} (a : Schedule) (W : Observation.Grid n I) (Q : FieldLaw 2)
    (p : Seminorm ℝ (SpinTest 2)) (d : ℝ) (M : SpinTest 2 → ℝ) (N : ℕ)
    (t : Fin n → Fin n → ℝ) (b : Fin n → I → ℝ)
    (link : Fin n → Fin n → I → Field 2) : Prop where
  count : (n:ℝ) ≤ a.N * (a.b^3)^N
  window : Window a W p d N t link
  comparison : ∀ f, p f ≤ 1 →
    a.Compared d N (tiltAt W Q b link f) (W.polynomial Q b) (M f)

theorem calibrate (hd : a.d₀ ≤ d) (hp : Continuous p)
    (h : ∀ᶠ n in atTop, Fitted a (R.grid n) Q p d M n
      (displacement R τ n) (R.a n) (R.link n)) :
    (∃ L : Tilt.Calibration (R.trial Q) p M, L.C = a.ceiling) ∧ R.Decay p a.D τ := by
  have ha : Aligned a R Q p d M :=
    ⟨hd,hp,h.mono (fun _ hi => hi.count),h.mono (fun _ hi => hi.window.linear),
      h.mono (fun _ hi => hi.comparison)⟩
  refine ⟨⟨ha.calibration,ha.ceiling⟩,?_⟩
  filter_upwards [h] with n hi f hf i j
  rw [neg_mul]
  exact hi.window.point f hf i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
