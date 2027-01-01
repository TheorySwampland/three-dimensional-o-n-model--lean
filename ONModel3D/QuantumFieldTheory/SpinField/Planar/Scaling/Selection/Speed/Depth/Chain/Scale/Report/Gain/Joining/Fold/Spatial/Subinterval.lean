module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Scope

/-! Run a single uniform estimate for all symmetric subintervals of an actual
horizon. The endpoint parameter is free over every fixed physical sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Filter

def sample (v : ℕ) := (Nat.unpair v).1

def span (R : ℕ → ℕ) (v : ℕ) := min (Nat.unpair v).2 (R (sample v))

def start (R : ℕ → ℕ) (v : ℕ) := R (sample v) - span R v

theorem sample_pair (s t : ℕ) : sample (Nat.pair s t) = s := by
  simp [sample]

theorem span_pair {R : ℕ → ℕ} {s t : ℕ} (h : t ≤ R s) : span R (Nat.pair s t) = t := by
  simp [span,sample_pair,min_eq_left h]

theorem start_pair (R : ℕ → ℕ) (s t : ℕ) (h : t ≤ R s) (i : ℕ) :
    start R (Nat.pair s t) + (t+i) = R s + i := by
  rw [start,span_pair h,sample_pair]
  omega

theorem offset {R : ℕ → ℕ} {v i : ℕ} (h : i < 2*span R v) :
    start R v + i < 2 * R (sample v) ∧
    ((start R v + i : ℕ) : ℤ) - R (sample v) = (i : ℤ) - span R v := by
  have hh : span R v ≤ R (sample v) := min_le_right ..
  unfold start
  omega

theorem all_spans {l : Filter ℕ} {P : ℕ → Prop} (h : ∀ᶠ v in comap sample l, P v) :
    ∀ᶠ s in l, ∀ t, P (Nat.pair s t) := by
  obtain ⟨V,hV,he⟩ := mem_comap.mp h
  filter_upwards [hV] with s hs t
  exact he (show sample (Nat.pair s t) ∈ V by rwa [sample_pair])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
