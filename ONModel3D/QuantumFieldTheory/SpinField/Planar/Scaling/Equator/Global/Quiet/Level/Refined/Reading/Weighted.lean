module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Concrete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Table.Pole
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Table.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Scaled
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Dyadic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm

/-! The weighted physical energy table admits an integral
whose pointwise integrand is read on a single circular partition
at any sufficiently fine spacing. The spacing can depend on the
angular resolution and on the latitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

open Set Metric Real
open Physical (arc core hull north south first last)
open UniqueCFT.Geometry (angleWidth angleWidth_pos)

variable {n k l : ℕ} {s t a b κ : ℝ} {E F : Set ℂ} {f : Set ℂ → ℝ}

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open Corner (Rotations rotateSphere)
open Corner.Shape (reading_fixed)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {ξ : ℝ → H} {x Ω : H}
    {z : ℝ × ℝ} {T : ℝ}

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Loop.Ratio (radius)
open Loop (Weight patch)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2} {η : ℝ × ℝ → ℝ}

/-- A single value determined using the two disks and the two
averaged short arcs of a common refinement. -/
def EndValue (G : Ground H) (x : H) (z : ℝ × ℝ) (n : ℕ) (b : ℝ) : Prop :=
  ∀ᶠ a in 𝓝[>] (0:ℝ),
    let κ := radius z
    ∃ K : Finset ℂ, Covers κ a K ∧ ∃ g : Finset (Finset (Labels n a K)) → ℝ,
      Mesh (Table.net G z) x G.vacuum κ a (overlay n κ a K) g ∧
      let u := value (Table.net G z) x G.vacuum κ a (overlay n κ a K) g
      b = Table.ends (u (core κ)) (u (hull κ)) (arcMean n u κ) (Loop.arc n)

def Weighted (η : ℝ × ℝ → ℝ) (G : Ground H) (x : H) (n : ℕ) : Prop :=
  ∃ f : ℝ × ℝ → ℝ, Integrable (fun z => η z * f z) ∧ energyTable G x η n = (∫ z, η z * f z) ∧
    ∀ θ : ℝ, ∀ᵐ r : ℝ, (θ,r) ∈ patch → EndValue G x (θ,r) n (f (θ,r))

open Loop.Time
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sweep (PlanarMap)
open Refined.Table (raw reference change)
open Latitude (Short relativeTable)

variable {τ : ℕ → ℝ} {V : Filter Light.Index}

theorem from_table [TopologicalSpace.SeparableSpace H] (q : Lower.Source G τ V)
    (p : Corner.Polar G (ξ T)) (hg : Rotations G ξ)
    (hd : ∀ s : ℝ, 0 < s → PlanarMap G.vacuum (planeNet G.net) (planeNet G.net) (fun u => s • u))
    (hw : Weight η) (hs : tsupport η ⊆ patch) (hn : 0 < n)
    (h₁ : Short 1 (Loop.arc n)) (h₂ : Short 1 (2*Loop.arc n))
    (hr : Readable (ξ T) (planeNet G.net) η n)
    (hv : Integrable fun z => η z * reference G z n)
    (hm : ∀ θ : ℝ, ∀ᵐ r : ℝ, (θ,r) ∈ patch →
      EndValue G (ξ T) (θ,r) n (Table.table G (ξ T) (θ,r) n)) :
    Weighted η G (ξ T) n := by
  obtain ⟨hi,he⟩ := Table.change_integral p hg ⟨q.planar,q.circles⟩ hw hs h₁ h₂
  have hu : Integrable (fun z => η z * raw G (ξ T) z n) := hr.integrable
  have hd' : Integrable (fun z => η z * raw G (ξ T) z n - η z * reference G z n) := hu.sub hv
  let f z := raw G (ξ T) z n - reference G z n + change G (ξ T) z n
  have hf : (fun z => η z * f z) =
      fun z => η z * raw G (ξ T) z n - η z * reference G z n + η z * change G (ξ T) z n := by
    funext z
    unfold f
    rw [mul_add,mul_sub]
  refine ⟨f,?_,?_,?_⟩
  · rw [hf]
    exact (hu.sub hv).add hi
  · change ((∫ z, η z * raw G (ξ T) z n) - ∫ z, η z * reference G z n) +
      relativeTable G (ξ T) η n = _
    rw [← he,← integral_sub hu hv,← integral_add hd' hi,hf]
  intro θ
  filter_upwards [hm θ,Table.ae_expansion q hg p.unit hn hd θ] with r hr he' hz
  rw [← show Table.table G (ξ T) (θ,r) n = f (θ,r) from he' hz]
  exact hr hz

theorem weighted (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Weight η) (hs : tsupport η ⊆ patch) (hr : OnSource hν hS hp P (Reads η)) :
    OnSource hν hS hp P (fun G ξ _ _ => ∀ᶠ T in atTop, ∀ᶠ j : ℕ in atTop,
      Weighted η G (ξ T) (2^j)) := by
  intro hP Δ hΔ hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have he := finite_table hν hS hp hP Δ hΔ hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hn hu hW ht
    (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht fun n => Real.exp_neg (t n)
  have hd := scaled hν hS p P t ht hl hn U hu W hW K hD hY
  have hg := Disk.rotations hν hS hp hP Δ hΔ hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hv := Corner.polar_source hν hS hp (Disk.rotations hν hS hp) (prepared hν hS hp)
    hP Δ hΔ hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  obtain ⟨j₀,h₀⟩ := (hr hP Δ hΔ hc t ht hl hn U hu W hW ρ hρ x X r K hD hY).exists
  obtain ⟨_,_,hobs⟩ := Physical.observe hν q hu (Light.Plane.nested_le U hW) ht hd
  filter_upwards [he,h₀,eventually_ge_atTop 1] with T hm hT ht'
  filter_upwards [eventually_ge_atTop j₀,Table.short_mesh] with j hj hh
  refine from_table q (hv T ht') hg hd hw hs (pow_pos two_pos _) hh.1 hh.2 (hT j hj) ?_ ?_
  · exact Table.extend_signed (fun _ hw' hn' hs' =>
      hobs.vacuum_integrable hw' hn' hs' (pow_pos two_pos _)) hw hs
  intro θ
  filter_upwards [hm θ] with r hg' hz
  exact hg' hz _ (pow_pos two_pos j)

/-- The remaining limit request formulated entirely on the finite
single-region values. Only one function at each angular resolution
is needed. -/
def EndLimit (η : ℝ × ℝ → ℝ) (G : Ground H) (ξ : ℝ → H) (F : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∀ᶠ T in atTop, ∀ f : ℕ → ℝ × ℝ → ℝ,
    (∀ᶠ j : ℕ in atTop, Integrable (fun z => η z * f j z) ∧
      ∀ θ : ℝ, ∀ᵐ r : ℝ, (θ,r) ∈ patch → EndValue G (ξ T) (θ,r) (2^j) (f j (θ,r))) →
      Tendsto (fun j : ℕ => ∫ z, η z * f j z) atTop
        (𝓝 (∫ z, Loop.latitude η (capEnergy F Δ T) z))

theorem through_end (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Weight η) (hs : tsupport η ⊆ patch) (hr : OnSource hν hS hp P (Reads η))
    (he : OnSource hν hS hp P (EndLimit η)) : OnSource hν hS hp P (Level.Refined η) := by
  classical
  apply through_energy hν hS hp hw hs
  intro hP Δ hΔ hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have hh := weighted hν hS hp hw hs hr hP Δ hΔ hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hv := he hP Δ hΔ hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  filter_upwards [hh,hv] with T h₁ h₂
  have hpick {α : Type} [Nonempty α] {p : ℕ → α → Prop}
      (h : ∀ᶠ n in atTop, ∃ y, p n y) : ∃ f : ℕ → α, ∀ᶠ n in atTop, p n (f n) := by
    let f n := if k : ∃ y, p n y then k.choose else Classical.arbitrary α
    refine ⟨f,?_⟩
    filter_upwards [h] with n k
    simpa only [f,dite_eq_left k] using k.choose_spec
  unfold Weighted at h₁
  obtain ⟨f,hf⟩ := hpick h₁
  exact (h₂ f (hf.mono fun _ hj => ⟨hj.1,hj.2.2⟩)).congr' (hf.mono fun _ hj => hj.2.1.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading
