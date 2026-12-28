module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Radial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! The starting magnetic class for the heated covariance. Every
member is determined by the field law on the given realization. The
point-kernel limit and its integral formula are consequences of that
realization and of the mass bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Infrared (Dipole Cubic)
open Reheat (profile)
open scoped Topology

/-- The current-temperature response on all starting shapes. -/
def base (P : FieldLaw 2) (H A : Dipole) (r : Spacing) (s : ℝ) : Set ℝ :=
  {v | ∃ (hs : 0 < s) (γ : Cubic) (u : Shape), u ∈ Kernel.region (H.rotate γ) A ∧
    v = Kernel.normalized P r ⟨s,hs⟩ u}

def pointResponse (P : FieldLaw 2) (r : Spacing) (s : ℝ) (_γ : Cubic) (u : Shape) : ℝ :=
  if hs : 0 < s then Kernel.normalized P r ⟨s,hs⟩ u else 0

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ} {t : ℝ}
    {ℓ : ℕ → ℕ} {P Q : FieldLaw 2} {H A : Dipole} {r : ℝ}

theorem readings_of_heated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t ℓ Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hz : Tendsto (fun i => rate betaChi T m (ℓ i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) (hH : H.Inside)
    (hi : Disjoint (tsupport ⇑H.1) (tsupport ⇑H.2)) (hA : A.Outside)
    (ha : Separated A) (hr : 0 < r) :
    Readings (fun i => XY.freeState (temperature betaChi T (ℓ i) t)) (probeUnit ν S p)
      (fun i => reciprocal (ℓ i) (h.pos i)) r hr H A (profile P)
      (pointResponse P ⟨r,hr⟩) (base P H A ⟨r,hr⟩) := by
  have hb := (Reheat.eventually_band hT ht h.strict.tendsto_atTop).mono fun _ h' =>
    Length.in_band h'
  have hrad := Reheat.kernel_radial hν hS hp h hT ht hz
  filter_upwards [eventually_ge_atTop r] with s hs hs' γ
  have he : pointResponse P ⟨r,hr⟩ s γ = Kernel.normalized P ⟨r,hr⟩ ⟨s,hs'⟩ := by
    funext u
    simp only [pointResponse, dite_eq_left hs']
  rw [he]
  exact ⟨Kernel.magnetic hν hS hp (vanishing_reciprocal h.strict h.pos) hb h.heated hrad hg ha
    (Kernel.injective hH hi hA ha hs γ), fun u hu => ⟨hs', γ, u, hu, rfl⟩⟩

/-- The upper input on the same zero-mass realization, with no
hypotheses about moving magnetic limits or smearing identities. -/
theorem source_of_heated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p (Unit.T ν) t ℓ Q P) (hT : Tendsto (Unit.T ν) atTop atTop)
    (ht : 0 ≤ t) (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (ℓ i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) (hH : H.Inside) (hH' : H.Admissible)
    (hi : Disjoint (tsupport ⇑H.1) (tsupport ⇑H.2)) (hA : A.Outside)
    (ha : Separated A) (hr : 0 < r) {F : ℕ → ℝ → Set ℝ} {M : ℝ} {i : ℕ}
    (hbase : ∀ᶠ s in atTop, base P H A ⟨r,hr⟩ s ⊆ F i s)
    (hb : ∀ j, Bound (F j) M) (hf : ∀ j, ∀ δ : ℝ, 0 < δ → FixedOrder ν t ℓ F j δ) :
    Source ν t ℓ P (profile P) H A r := by
  have hd := readings_of_heated hν hS hp h hT ht hz hg hH hi hA ha hr
  refine source_of_readings (i := i) (V := pointResponse P ⟨r,hr⟩)
    (ν := fun j => XY.freeState (temperature betaChi (Unit.T ν) (ℓ j) t))
    (vanishing_reciprocal h.strict h.pos) hS h.heated hg hH' ha hr ?_ hb hf
  filter_upwards [hd,hbase] with s hs hx hs' γ
  exact ⟨(hs hs' γ).1, fun u hu => hx ((hs hs' γ).2 u hu)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
