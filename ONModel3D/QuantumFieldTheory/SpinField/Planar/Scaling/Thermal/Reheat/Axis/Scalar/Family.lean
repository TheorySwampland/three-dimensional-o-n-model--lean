module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Dilation.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primitive.Ray.Amplitude

/-! The assembly uses only the differentiated spin-two insertion
and its separated readings. Continuity of its diagonal vacuum norm
already suffices for the trace amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical MeasureTheory QFTInfra.Foundation
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open scoped InnerProductSpace

def RegularAtProbes (F : Entries) : Prop :=
  ∀ (p : Probe) (i j : Fin 3) (x : Point 2), Function.Injective (Fin.cons x p.position) →
    DifferentiableAt ℝ (F p.n p.label p.position i j) x

def Rescaled (Q : FieldLaw 2) (r : ℝ) (F F' : Entries) : Prop :=
  ∀ (p : Probe) (i j : Fin 3) (x : Point 2), Function.Injective (Fin.cons x p.position) →
    F' p.n p.label p.position i j x =
      r^3 * factor Q r p * F p.n p.label (r • p.position) i j (r • x)

structure TensorFamily (K : Set (FieldLaw 2)) (D : ℝ) where
  chart : ∀ Q ∈ K, Reflection Q
  tensor : ∀ Q, Q ∈ K → Entries
  bound : ∀ Q hQ, Bounds (chart Q hQ) (tensor Q hQ) D
  regular : ∀ Q hQ, RegularAtProbes (tensor Q hQ)
  shift : ∀ Q hQ r, 0 < r → ∀ hR, Rescaled Q r (tensor Q hQ)
    (tensor (action (Real.log r) Q) hR)
  diagonal : ∀ t > (1/2:ℝ), Continuous fun x : K => ‖(bound x x.property).vector t‖^2

variable {K : Set (FieldLaw 2)} {D : ℝ}
    {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ}
    {B : Reflection Q} {F : Entries}

private theorem pair (h : Bounds B F D) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    ⟪h.vector t,h.vector s⟫_ℂ = (‖h.vector ((t+s)/2)‖^2 : ℝ) := by
  have aux {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
      ⟪h.vector u,h.vector v⟫_ℂ = (‖h.vector ((u+v)/2)‖^2 : ℝ) := by
    let r := (v-u)/2
    have hr : 0 ≤ r := by unfold r; linarith
    rw [show v = u+r+r by unfold r; ring,← h.time (add_pos_of_pos_of_nonneg hu hr) hr,
      ← B.symmetric hr,h.time hu hr,inner_self_eq_norm_sq_to_K,
      show (u+(u+r+r))/2 = u+r by ring]
    norm_cast
  rcases le_total t s with hts | hst
  · exact aux ht hts
  rw [← inner_conj_symm,aux hs hst,Complex.conj_ofReal,add_comm s]

namespace TensorFamily

variable (L : TensorFamily K D)

open Classical in
def amplitude (Q : FieldLaw 2) : ℝ := if hQ : Q ∈ K then (L.bound Q hQ).amplitude else 0

theorem amplitude_eq (hQ : Q ∈ K) : L.amplitude Q = (L.bound Q hQ).amplitude := by
  rw [amplitude,dite_eq_left hQ]

theorem nonnegative (hQ : Q ∈ K) : 0 ≤ L.amplitude Q := by
  rw [L.amplitude_eq hQ,Bounds.amplitude]
  exact sq_nonneg _

theorem continuous [FirstCountableTopology K] : ContinuousOn L.amplitude K := by
  refine amplitude_continuousOn_of_mem K L.amplitude L.chart L.tensor D L.bound
    (fun _ hQ => L.amplitude_eq hQ) fun t ht s hs => ?_
  simp_rw [pair _ (by linarith only [ht] : 0 < t) (by linarith only [hs] : 0 < s)]
  exact Complex.continuous_ofReal.comp (L.diagonal ((t+s)/2) (by linarith))

theorem reads (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hsub : K ⊆ family S) (hQ : Q ∈ K)
    (hi : ∀ s, action s Q ∈ K) (r : ℝ) (hr : 0 < r) :
    ‖(L.bound Q hQ).leg (r/2)‖^2 = (r^6)⁻¹ * L.amplitude (action (Real.log r) Q) := by
  rw [L.amplitude_eq (hi _)]
  exact (L.bound Q hQ).amplitude_rescaled (L.bound _ (hi _)) hS hg hη hc hC (hsub hQ) hr
    (divergence_dilate Q r hr (L.shift Q hQ r hr (hi _)) (L.regular Q hQ))

theorem joint (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hsub : K ⊆ family S) (hQ : Q ∈ K)
    (hi : ∀ s, action s Q ∈ K) (hs : Spherical (L.bound Q hQ)) :
    ∃ σ : Measure EnergyPoint, Law (kernel L.amplitude Q) σ :=
  hs.joint (L.reads hS hg hη hc hC hsub hQ hi)

end TensorFamily
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
