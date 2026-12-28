module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Wave
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Dual
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Board

/-! The plane vectors of the genuine finite-rank slit and the signed
operator are close after any number of transfer steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical InnerProductSpace Topology
open CenterPlane (observed)
open Stiffness.Markov (given reindex_symm)
open Transfer (plane atPlane advance forward)
open Wall (Observable vacuum)

theorem wave_eq {p : ℕ} {X : Observable} {f : SpinConfiguration 2 → ℝ} (hf : MemLp f 2 vacuum)
    (h : given Transfer.law (plane p) X =ᵐ[vacuum] atPlane p f) :
    wave p X = hf.toLp f := by
  apply Lp.ext
  refine (wave_ae p X).trans (EventuallyEq.trans ?_ hf.coeFn_toLp.symm)
  filter_upwards [(backward p).quasiMeasurePreserving.ae h] with σ hσ
  exact hσ.trans (congrArg f (reindex_symm (Transfer.move p).symm σ))

theorem wave_scaled {r : ℕ} {s : ℝ} (K : Kernel ↥(square r)) (hs : 0 ≤ s) (p : ℕ) :
    wave p (read r (K.scaled hs)) = s • wave p (read r K) := by
  have he : ⇑(read r (K.scaled hs)) = s • ⇑(read r K) := funext (read_scaled K hs)
  have ht : given Transfer.law (plane p) (read r (K.scaled hs)) =ᵐ[vacuum]
      s • given Transfer.law (plane p) (read r K) := by
    rw [he]
    exact condExp_smul ..
  apply Lp.ext
  refine (wave_ae p _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul s _).symm)
  filter_upwards [(backward p).quasiMeasurePreserving.ae ht,wave_ae p (read r K)] with σ hσ he
  exact hσ.trans (congrArg (s • ·) he.symm)

section Image

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : H →L[ℝ] H}
  (A : Transfer.Plane L)

def image (x : H) : Space := (A.mem x).toLp _

theorem image_norm (x : H) : ‖image A x‖ = ‖x‖ := by
  have he : ‖image A x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← A.norm]
    refine integral_congr_ae ?_
    filter_upwards [show ⇑(image A x) =ᵐ[vacuum] A.value x from MemLp.coeFn_toLp _] with σ hσ
    simp only [Real.inner_apply,hσ,sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem propagate {r : ℕ} {x : H} {K : Kernel ↥(square r)} {T : Square.Map r}
    (hT : Implements K T)
    (he : given Transfer.law (plane 1) (Square.wall T) =ᵐ[vacuum] atPlane 1 (A.value (L x)))
    {p : ℕ} (hp : 1 ≤ p) : wave p (read r K) = image A ((L ^ p) x) := by
  apply wave_eq
  induction p, hp using Nat.le_induction with
  | base =>
    rw [pow_one]
    exact (Layer.conditional hT).trans he
  | succ p hp ih =>
    have h := advance (p := p) ((A.mem ((L^p) x)).integrable one_le_two)
      (A.step ((L^p) x))
    rw [pow_succ']
    exact (forward (below hp K)).trans ((condExp_congr_ae ih).trans h)

end Image

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {a : ℝ}
  {b : Board l N a} {K : Board.Patch N a} {T : ∀ i, Square.Map (size a (N i))}
  {F : b.Action}

def vector (b : Board l N a) (F : b.Action) (i : ι) (p : ℕ) : Space :=
  image (b.rep i) ((b.L i ^ p) (leg (b.reverse i) (F i) (b.v 0 i)))

theorem vector_norm (i : ι) (p : ℕ) : ‖vector b F i p‖ = b.energy i (F i) p :=
  image_norm _ _

theorem trace (h : b.Fitted K T F) :
    ∀ᶠ i in l, ∀ p : ℕ, 1 ≤ p → wave p (read _ (K i)) =
      vector b (fun i => (b.B i).act (T i)) i p := by
  filter_upwards [h.kernel,b.slit] with i hi hsl p hp
  exact propagate (b.rep i) hi.2.1 (hsl _ _ hi.1 hi.2.1) hp

theorem fitted (h : b.Fitted K T F) (ha : ∀ᶠ i in l, Isometry (image (b.rep i)))
    {u : ι → ℕ} (hu : ∀ᶠ i in l, 1 ≤ u i) :
    Tendsto (fun i => dist (wave (u i) (read _ (K i))) (vector b F i (u i))) l (𝓝 0) := by
  have ht := h.first.add h.second
  rw [add_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [trace h,ha,hu] with i hi hrep hp
  rw [hi _ hp,vector,vector,hrep.dist_eq]
  exact (heat_le (b.rep i).contraction _ _ _).trans (leg_le ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end
