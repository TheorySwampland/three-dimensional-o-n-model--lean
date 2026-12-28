module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Correction

/-! Identification of the pressure constant on each fixed law. The
vacuum value is read on a single realization. The strong-source cap
expansion measures only the excess above that vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop

open Filter Set
open scoped Topology

open MeasureTheory Real

theorem Expansion.add_const {η : ℝ × ℝ → ℝ} {u : ℝ → ℝ → ℝ} {f : ℝ}
    (h : Expansion η u f) (hw : Weight η) (q : ℝ) :
    Expansion η (fun T s => q + u T s) (q + f) := by
  obtain ⟨c, ε, ht, he⟩ := h
  refine ⟨c, ε, ht, ?_⟩
  filter_upwards [he] with T hT
  refine ⟨hT.1, ?_, fun z hz r hr => ?_⟩
  · have hq := (hw.cancel q 0).1
    refine (hq.add hT.2.1).congr (.of_forall fun z => ?_)
    simp only [Pi.add_apply, latitude, zero_mul, add_zero]
    ring
  · rw [add_assoc, add_sub_add_left_eq_sub]
    exact hT.2.2 z hz r hr

variable {X : Type*} [TopologicalSpace X]

/-- At one fixed field, the table supplying the vacuum and the
weighted spherical experiment use one common additive convention. -/
structure Experiment (Y : ℝ → X) (M : ℕ → ℝ → ℝ) (P : X) (f : ℝ) where
  t : ℕ → ℝ
  q : ℝ
  η : ℝ × ℝ → ℝ
  J : ℝ → ℝ × ℝ → ℝ
  d : ℝ → ℕ → ℕ → ℝ × ℝ → ℝ
  u : ℝ → ℝ → ℝ
  A : ℝ → ℝ
  C : ℝ → ℝ
  late : Tendsto t atTop atTop
  realization : Tendsto (Y ∘ t) atTop (𝓝 P)
  vacuum : Window.ReadingLimit M t 0 q
  weight : Weight η
  tube : Tube J d A C
  latitude : LatitudeLimit η J d (fun T s => q + u T s)
  cap : Expansion η u f

variable {Y : ℝ → X} {M : ℕ → ℝ → ℝ} {K F O : Set X} {S : ℝ → X → X}
  {P : X} {m f : X → ℝ} {b : ℝ → ℝ} {t₀ : ℝ}

/-- At a fixed law the two extremes in the angular comparison coincide.
This aligns the physical vacuum with the intrinsic potential. -/
theorem Experiment.identify (h : Experiment Y M P (f P)) (ha : AngularLimit Y K S m M)
    (hP : P ∈ fixed K S) : m P = -f P := by
  obtain ⟨R, hr⟩ := ha
  obtain ⟨a, hlim, hlo, hhi⟩ := hr h.t P hP.1 h.late h.realization 0
  rw [hP.2] at hlo hhi
  have he := (le_antisymm hlo hhi).trans (hlim.unique h.vacuum)
  exact he.trans (h.tube.value h.weight h.latitude (h.cap.add_const h.weight h.q))

/-- Reinterpret a correction calibrated by the negative pressure
constant as one calibrated by the angular potential. All lattice
values and thresholds stay unchanged. -/
def correction (E : Peak.Correction Y F O (-f) b t₀) (he : EqOn m (-f) F) :
    Peak.Correction Y F O m b t₀ where
  β := E.β
  ν := E.ν
  B := E.B
  M := E.M
  T := E.T
  D := E.D
  G := E.G
  power := E.power
  rate := E.rate
  nonneg := E.nonneg
  bound := E.bound
  vanish := E.vanish
  bounded := E.bounded
  value t L R Q hQ hL hO hl hr hY := by
    rw [he hQ]
    exact E.value t L R Q hQ hL hO hl hr hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop
end
