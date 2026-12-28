module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Visit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! The exceptional time set on the actual magnetic trajectory. Every
point in a good window belongs to the prescribed visit set of the same
fixed law. A visit set can also impose a late-mesh condition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window

open Critical Critical.Interaction MeasureTheory NonGaussian Orbit Filter Set
open Selection.Speed (spacing)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {m δ D : FieldLaw 2 → ℝ} {r s ε : ℝ} {V : FieldLaw 2 → Set Spacing}

def missed (F : Set (FieldLaw 2)) (V : FieldLaw 2 → Set Spacing) (L : ℝ) : Set ℝ :=
  {t | ∀ μ ∈ F, ∃ u : ℝ, |u| ≤ L ∧ spacing (t + u) ∉ V μ}

theorem avoids_missed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hV : ∀ μ ∈ fixed (clusterLaws ν S p) (timeAct p),
      V μ ∈ atBot ⊓ comap (law ν S (probeUnit ν S p)) (𝓝 μ)) (L w : ℝ) :
    let F := fixed (clusterLaws ν S p) (timeAct p)
    Avoids (law ν S (probeUnit ν S p) ∘ spacing) F (enlarge (missed F V L) w) := by
  intro F t μ hμ ht hY
  have hd := (scales_iff hν hS hp hμ).mpr rfl
  filter_upwards [fixed_window hν hS hp ht hY hd (hV μ hμ) (w + L) zero_lt_one] with i hi
  rintro ⟨u, hu, hwu⟩
  obtain ⟨v, hv, hbad⟩ := hu μ hμ
  have hk := (hi (u - t i + v) ((abs_add_le _ _).trans (add_le_add hwu hv))).1
  rw [show t i + (u - t i + v) = u + v by ring] at hk
  exact hbad hk

theorem probe_length (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    (a : Axis (clusterLaws ν S p) (timeAct p) δ D r)
    (hV : ∀ μ ∈ fixed (clusterLaws ν S p) (timeAct p),
      V μ ∈ atBot ⊓ comap (law ν S (probeUnit ν S p)) (𝓝 μ))
    (L t₀ : ℝ) (he : 0 < ε) :
    let F := fixed (clusterLaws ν S p) (timeAct p)
    ∀ᶠ T in atTop, ∀ t ≥ t₀, length (missed F V L) t T / T < ε := by
  have := OrderedPhase.fieldLaw_t2Space 2
  obtain ⟨d⟩ := Peak.field_gauge (fixed_compact hν hS hp)
  exact uniform_length (probe_evolution hν hS hp hi hu) (clusterLaws_compact hν hS hp)
    a (probe_trajectory hν hS hp)
    (fun ht hY _ => tendsto_timeAct hν hS hp ht hY tendsto_const_nhds)
    d (avoids_missed hν hS hp hV L r) he t₀

theorem probe_count (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    (a : Axis (clusterLaws ν S p) (timeAct p) δ D r)
    (hV : ∀ μ ∈ fixed (clusterLaws ν S p) (timeAct p),
      V μ ∈ atBot ⊓ comap (law ν S (probeUnit ν S p)) (𝓝 μ))
    (L t₀ : ℝ) (hs : 0 < s) (he : 0 < ε) :
    let F := fixed (clusterLaws ν S p) (timeAct p)
    ∀ᶠ n : ℕ in atTop, ∀ t ≥ t₀, count (missed F V L) s t n / n < ε := by
  have := OrderedPhase.fieldLaw_t2Space 2
  obtain ⟨d⟩ := Peak.field_gauge (fixed_compact hν hS hp)
  exact uniform_count (probe_evolution hν hS hp hi hu) (clusterLaws_compact hν hS hp)
    a (probe_trajectory hν hS hp)
    (fun ht hY _ => tendsto_timeAct hν hS hp ht hY tendsto_const_nhds)
    d hs (avoids_missed hν hS hp hV L (s + r)) he t₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window
end
