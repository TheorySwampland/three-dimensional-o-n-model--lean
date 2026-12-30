module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Shape.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Average.Quotient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Mix.Reading
public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics
public import UniqueCFT.Entropy.Pulse.Net

/-! The relative entropy reading of a clipped polar graph is bounded
by that of the outer disk. Simultaneously moving both vectors and
the algebra by a unitary leaves the reading unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Shape

open Filter Metric Real Set
open scoped Topology

variable {a b α β c d r s t h B C K L ε : ℝ} {z : ℂ}

open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)

variable {f g u : C(Circle, ℝ)}

open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone)
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Mix (reading reading_unit reading_mono reading_nonneg Admissible)
open Corner.Average (OrderedLayer Window GapSuper)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x Ω : H} {M : VonNeumannAlgebra H} {η : ℝ → ℝ}

open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open Corner.Linear (cost)

/-- The profile reading on the physical net. -/
def value (G : Ground H) (x : H) (a b r : ℝ) (f : C(Circle, ℝ)) : ℝ :=
  reading (planeNet G.net (region a b r f)) x G.vacuum

def outer (G : Ground H) (b : ℝ) : VonNeumannAlgebra H :=
  planeNet G.net (ball 0 (radius b))

theorem Zone.ordered (w : Zone a b) (hΩ : ‖G.vacuum‖ = 1)
    (hx : Admissible (outer G b) x G.vacuum) :
    OrderedLayer (value G x a b) (reading (outer G b) x G.vacuum) where
  order {_ s _ g} h := reading_mono (hx.mono hΩ
    (planeNet_monotone _ (w.region_subset s g))) hΩ (planeNet_monotone _ (region_mono h))
  nonneg _ _ := reading_nonneg _ _ hΩ
  bound r f := reading_mono hx hΩ (planeNet_monotone _ (w.region_subset r f))

theorem value_zero (w : Zone a b) (hr : r ∈ Icc a b) (G : Ground H) (hx : ‖x‖ = 1) :
    value G x a b r 0 =
      relative (planeNet G.net (ball 0 (2*tan (r/2)))) (expect x) (expect G.vacuum) := by
  rw [value,region_zero w hr,reading_unit hx]
  rfl

theorem cost_conjugate (U : Motion H) (M : VonNeumannAlgebra H) (x Ω : H) :
    cost (conjugate U M) (U x) (U Ω) = cost M x Ω := by
  unfold cost relative
  apply congrArg UniqueCFT.Entropy.Kosaki.entropyIntegral
  funext t
  unfold score iSup
  refine congrArg sSup ?_
  ext r
  have hu (y : H) (A : H →L[ℂ] H) : expect (U y) (U.conjStarAlgEquiv A) = expect y A := by
    rw [expect_apply,expect_apply,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      U.symm_apply_apply,U.inner_map_map]
  have he (A : H →L[ℂ] H) :
      2 * (expect (U x) (U.conjStarAlgEquiv A)).re -
        (t * (expect (U x) (star (U.conjStarAlgEquiv A) * U.conjStarAlgEquiv A)).re +
          (expect (U Ω) (U.conjStarAlgEquiv A * star (U.conjStarAlgEquiv A))).re) =
      2 * (expect x A).re - (t * (expect x (star A * A)).re + (expect Ω (A * star A)).re) := by
    rw [← map_star,← map_mul,← map_mul,hu,hu,hu]
  constructor
  · rintro ⟨⟨A,hA⟩,rfl⟩
    obtain ⟨a,rfl⟩ : ∃ a, U.conjStarAlgEquiv a = A :=
      ⟨_,U.conjStarAlgEquiv.apply_symm_apply A⟩
    rw [mem_conjugate,StarAlgEquiv.symm_apply_apply] at hA
    exact ⟨⟨a,hA⟩,(he a).symm⟩
  · rintro ⟨A,rfl⟩
    exact ⟨⟨U.conjStarAlgEquiv A.val,by rw [mem_conjugate,StarAlgEquiv.symm_apply_apply]; exact A.property⟩,he A.val⟩

theorem reading_fixed (U : Motion H) (hx : U x = x) (hΩ : U Ω = Ω) (M : VonNeumannAlgebra H) :
    reading (conjugate U M) x Ω = reading M x Ω := by
  have he := cost_conjugate U M (Read.Mix.direction x) Ω
  have hd : U (Read.Mix.direction x) = Read.Mix.direction x := by
    rw [Read.Mix.direction,map_smul,hx]
  rw [hd,hΩ] at he
  rw [reading,reading,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Shape
