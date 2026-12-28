module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Partner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Tip

/-!
# One angular estimate for all time-direction Ward identities

Only the fixed vector x enters the angle estimate and the logarithmic
form domains. The geometric data describe the one-leg flow, its
inversion on the diamond and its narrowing polar orbit on past cones.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Sector

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom
open UniqueCFT.Modular UniqueCFT.Modular.Logarithm UniqueCFT.Entropy.PulseWord.Algebra
open MeasureTheory Filter Set
open ConformalFieldTheory.Ward (RealTime)
open scoped InnerProductSpace BoundedContinuousFunction Topology Real Pointwise

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {M : VonNeumannAlgebra E} {D F U : Set (Point 2)}
    {W : JointDistribution 2 (Fin 2)} {Δ : ℝ} {n : ℕ}
    {θ : Conjugation E} {G : Set (E →L[ℂ] E)} {k : E → Point 2 →ᵇ ℂ}
    {a : ℕ → ℝ} {R : ℕ → ℝ → ℝ} {Y e d c : ℝ} {x : H}
    {A : ℕ → ℝ → StandardSubspace H} {B : ℕ → ℝ → StandardSubspace E}
    {K : ℝ → StandardSubspace H} {L : ℝ → ClosedSubmodule ℝ E}

/-- The ambient spaces on the exhausted past cones may be degenerate. -/
theorem realTime_of_angle (S : Sector J D H)
    (hM : Cyclic M J.vacuum.val) (hM' : Cyclic M.commutant J.vacuum.val)
    (hp : Pulses J M D) (he : Exchange J M D) (hw : J.Represents W)
    (hr : J.IsRegular) (hl : J.IsLocal) (had : J.adjoint 0 = 0)
    (hθ : θ.image M ≤ M) (hv : θ.act J.vacuum.val = J.vacuum.val)
    (hg : (M : Set (E →L[ℂ] E)) ⊆ G.centralizer.centralizer)
    (hex : ∀ a ∈ Submonoid.closure (G ∪ star G), Expands J D a)
    (ho : IsOpen D) (hu : U ∈ 𝓝 (0 : Point 2)) (huD : U ⊆ D)
    (hs : S.Continues Δ U) (hinv : S.Inverts F Δ θ)
    (hk : ∀ y ∈ trials J D, ∀ f, Inside F f →
      ⟪y, leg J 0 f⟫_ℂ = ∫ z, (f z : ℂ) * k y z)
    (hn : ∀ b, Y < b → Axis.Narrows J D F Δ (L b)
      (fun t => S.embed (polar (K b) (motion (K b) t x))) k)
    (ha : Tendsto a atTop atTop)
    (hmap : ∀ n b, Y < b → ∀ z ∈ (A n b).toClosedSubmodule, S.embed z ∈ (B n b).toClosedSubmodule)
    (hi : ∀ n b, Y < b → IntegrableOn (gap (A n b) x) (Ioi 0))
    (hj : ∀ n b, Y < b → IntegrableOn (gap (B n b) (S.embed x)) (Ioi 0))
    (hA : ∀ n b, Y < b → entropy (A n b) x / (2 * π) = Axis.baseline e d c (a n) b)
    (hB : ∀ n b, Y < b → entropy (B n b) (S.embed x) / (2 * π) ≤ R n b)
    (hf : ∀ n, Rigid.Smearing (fun u => R n (u - a n)) (a n + Y) e)
    (hK : ∀ b, Y < b → Axis.Exhausts (fun n => (A n b).toClosedSubmodule) (K b).toClosedSubmodule)
    (hL : ∀ b, Y < b → Axis.Exhausts (fun n => (B n b).toClosedSubmodule) (L b))
    (hx : ∀ b, Y < b → x ∈ (K b).toClosedSubmodule)
    {m : MomentFamily 2} {p : Kernel 2} (hb : IsJointWickPair m W)
    (hrep : RepresentsSeparated m p) (hsim : FirstZero.Ball.Similar p Δ) (l : Fin n → Fin 2) :
    RealTime Δ (W n l) := by
  have ht := Axis.polar_of_angle ha hmap hi hj hA hB hf hK hL hx
  obtain ⟨b, hy, hq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (by rw [Real.volume_Ioi]; exact ENNReal.top_ne_zero) ht
  have hd := dense_of_expansion hg hex
  have hred := S.reduces_of_future hM hM' hp hr hl had hθ hv hd hinv
    (fun _ h => (hn b hy).future hq hk hd h)
  have hunit := S.unitDiamond_of_reduces hM hM' hp he hw ho hu huD hs hred l
  exact (hunit.localRealTime hb hrep hsim).global hb hrep hsim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Sector
end
