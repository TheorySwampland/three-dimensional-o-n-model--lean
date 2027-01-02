module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single dyadic schedule controls all annuli and all observing algebras containing local balls of the prescribed clearance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy

open Set Metric Filter
open Refined.Cell (envelope)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open Cap.Window (Measurement)
open Cap.Reservoir (Charts)
open Cap.Pass (coefficient)
open Section (charge)
open Refined.Dyadic (step)
open scoped Topology InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {y Ω : H}
    {B : VonNeumannAlgebra H} {U : Motion H}
    {K : Submodule ℂ H} {s a b r u C q l A R t γ κ : ℝ}
    {N S T E : Set ℂ} {p : ℂ} {n j m : ℕ}

def budget (C γ q t : ℝ) (N n : ℕ) : ℝ :=
  Dyadic.cost (C*(1/step t N)^q) γ (step t (n+1))

theorem summable (ht : 0 < t) (hγ : 0 < γ) (C q : ℝ) (N : ℕ) :
    Summable (fun n => budget C γ q t N n / min (step t n) (step t (n+1))) :=
  Dyadic.summable ht hγ _

variable [TopologicalSpace.SeparableSpace H] [K.HasOrthogonalProjection]

theorem schedule (f : Charts M Ω U K q) (g : Read.Dyadic.Detects M Ω)
    (ht : 0 < t) (hk : κ ∈ Ioo (1:ℝ) 2) (h : Select.Aligned κ t E) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ᶠ N : ℕ in atTop, ∀ n ≥ N+7,
      ∀ {T : Set ℂ} {B : VonNeumannAlgebra H},
      (∀ p ∈ closure T, M (ball p (step t N)) ≤ B) → T.Nonempty →
      ∀ (i : Cyclic B Ω) (j : Cyclic B.commutant Ω), conjugate U B = B →
      Nest.Reduces i j K →
      Signal.Forecast M Ω U K i j κ t E T n (budget C γ q t N) := by
  obtain ⟨J,hJ,hj⟩ := h
  obtain ⟨R,hR,hr⟩ := Dyadic.bounded J
  obtain ⟨C,γ,hc,hγ,hh⟩ := uniform f g (J.card+36) hR
  have hu := (Dyadic.tends ht).comp (tendsto_add_atTop_nat 1)
  refine ⟨C,γ,hc,hγ,?_⟩
  obtain ⟨A,hA⟩ := eventually_atTop.1 ((hj.and (hu.eventually hh)).and (hu.eventually
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))))
  filter_upwards [eventually_ge_atTop A] with N hN n hn T B hw he i j hb hK k hk'
  have ha : N+7 ≤ k := hn.trans hk'
  have hd := finer ht ha
  have hd' := finer ht (Nat.le_succ_of_le ha)
  have hs := Dyadic.pos ht (k+1)
  have hp := Dyadic.pos ht N
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hA k (by omega)
  refine ⟨fun p hp' => (f.seamless.planar.isotone (ball_subset_ball ?_)).trans
    (hw p (subset_closure hp')),?_⟩
  · linarith only [hd,Dyadic.pos ht k]
  intro β inst x z c hy hx hz
  have hi : step t k = 2*step t (k+1) := by rw [Dyadic.half]; ring
  rw [hi]
  refine ⟨le_rfl,by linarith only [hs],by unfold budget Dyadic.cost; positivity,?_⟩
  exact fun _ _ _ hcut => h₂ hd' hw he i j hb hK c hy hx hz _ _ _
    (Dyadic.small hJ hk h₁ hs (le_of_lt h₃) hR hr hcut)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy
end
