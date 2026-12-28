module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Reflection
public import StressTensor.Conservation.Transverse
public import StressTensor.Conservation.Packet.Smooth
public import StressTensor.Conservation.Inversion

/-! Transfer the reflected stress packet to the mixed XY kernel. Only
the packet on the left is a pure stress word. The right-hand word keeps
each of its magnetic labels, even in the Gram bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Conservation

open Filter ScalarStressKernel
open scoped ContDiff

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

open Geometry.Color (kernel labels)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
  (IsSeparated IsSmoothOffDiagonal)
open QFTInfra.OsterwalderSchraderAxiom (timeReflection)
open StressTensor.Conservation (head_separated_iff)
open StressTensor.Conservation.Packet (moving singleton mirror)
local notation "MixedWord" => QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.PositiveWord
local notation "pairing" => QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.reflectedPairing

theorem kernel_smooth (hs : Smooth G) (hg : IsPolarized G) (l : ℕ → Fin 2) :
    IsSmoothOffDiagonal (kernel hg l) := by
  intro k m A
  let f := fun p : Config 2 k × Config 2 m => Fin.append p.1 p.2
  have hc : ContDiff ℝ ∞ f := by
    refine contDiff_pi.mpr fun i => ?_
    cases i using Fin.addCases <;> simp only [f, Fin.append_left, Fin.append_right] <;> fun_prop
  have hf : ContDiffOn ℝ ∞ (G (k + m) (labels l m A) ∘ f)
      {p : Config 2 k × Config 2 m | IsSeparated p.1 p.2} :=
    (hs (k + m) (labels l m A)).comp hc.contDiffOn (fun _ h => h)
  exact hf.congr fun p h => Geometry.Color.kernel_apply hg l h A

/-- The magnetic positions and their labels are stored in the same order. -/
def word (l : ℕ → Fin 2) (w : MixedWord) : Word where
  length := w.k + w.m
  label := labels l w.m w.polarization
  point := Fin.append w.x w.y
  distinct := w.separated
  positive := by
    intro i
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using w.stressTime i
    | right i => simpa only [Fin.append_right] using w.magneticTime i

private theorem time_frame (x : Point 2) : frame.mulVec (timeReflection 2 x) = x := by
  rw [frame_diagonal]
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec_diagonal, timeReflection]

private theorem mirror_frame (A : Tensor) : frame * mirror A * frame.transpose = A := by
  rw [frame_diagonal]
  exact StressTensor.Conservation.Packet.mirror_mirror A

private theorem cast_kernel (G : ScalarStressKernel 2 (Fin 2)) {k n : ℕ} (h : k = n)
    (l : Fin n → Fin 2 ⊕ Tensor) (x : Config 2 n) :
    G k (l ∘ Fin.cast h) (x ∘ Fin.cast h) = G n l x := by
  subst k
  rfl

private theorem labels_cons (l : ℕ → Fin 2) {k m : ℕ} (A : Tensor) (B : Fin k → Tensor) :
    labels l m (Fin.cons A B) =
      Fin.cons (.inr A) (labels l m B) ∘ Fin.cast (by omega : k + 1 + m = k + m + 1) := by
  have he : Sum.inr (α := Fin 2) ∘ Fin.cons A B = Fin.cons (.inr A) (.inr ∘ B) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [labels, he, Fin.append_cons]
  rfl

theorem pairing_singleton (hg : IsPolarized G) (l : ℕ → Fin 2)
    {x : Point 2} (hx : x 0 < 0) (A : Tensor) (w : MixedWord) :
    reflectedPairing G (word l (singleton x hx A)) (word l w) =
      pairing (kernel hg l) (singleton x hx A) w := by
  have hsep : IsSeparated (Fin.cons x w.x) w.y := by
    refine head_separated_iff.mpr ⟨w.separated, ?_, ?_⟩
    · intro i he
      exact (lt_trans hx (w.stressTime i)).ne (congrFun he 0).symm
    · intro j he
      exact (lt_trans hx (w.magneticTime j)).ne (congrFun he 0).symm
  rw [StressTensor.Conservation.Packet.singleton_pair, Geometry.Color.kernel_apply hg l hsep]
  have hl : transform frame ∘ (word l (singleton x hx A)).label = ![.inr A] := by
    funext i
    change Fin 1 at i
    fin_cases i
    change Sum.inr (α := Fin 2) (frame * mirror A * frame.transpose) = .inr A
    rw [mirror_frame]
  have hp : (fun i => frame.mulVec ((word l (singleton x hx A)).point i)) = ![x] := by
    funext i
    change Fin 1 at i
    fin_cases i
    exact time_frame x
  change G (1 + (w.k + w.m))
    (Fin.append (transform frame ∘ (word l (singleton x hx A)).label) (labels l w.m w.polarization))
    (Fin.append (fun i => frame.mulVec ((word l (singleton x hx A)).point i)) (Fin.append w.x w.y)) = _
  erw [hl, hp]
  rw [Fin.append_left_eq_cons, Fin.append_left_eq_cons, cast_kernel G, labels_cons,
    Fin.append_cons, cast_kernel G]
  rfl

theorem pairing_moving (hg : IsPolarized G) (l : ℕ → Fin 2)
    {x : Point 2} (hx : x 0 < 0) (b : Fin 3) (t : ℝ) (d : Fin 3) (w : MixedWord) :
    reflectedPairing G (word l (moving x hx b t d)) (word l w) =
      pairing (kernel hg l) (moving x hx b t d) w := by
  unfold moving
  split <;> exact pairing_singleton hg l _ _ w

theorem action_moving (hg : IsPolarized G) (l : ℕ → Fin 2)
    {x : Point 2} (hx : x 0 < 0) (b : Fin 3) (t : ℝ) (w : MixedWord) :
    action G (word l ∘ moving x hx b t) (word l w) =
      StressTensor.Conservation.Packet.action (kernel hg l) (moving x hx b t) w :=
  Finset.sum_congr rfl fun d _ => pairing_moving hg l hx b t d w

theorem gramSum_moving (hg : IsPolarized G) (l : ℕ → Fin 2)
    {x : Point 2} (hx : x 0 < 0) (b : Fin 3) (t s : ℝ) :
    gramSum G (word l ∘ moving x hx b t) (word l ∘ moving x hx b s) =
      StressTensor.Conservation.Packet.gramSum (kernel hg l) (moving x hx b t) (moving x hx b s) :=
  Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun e _ => pairing_moving hg l hx b t d (moving x hx b s e)

open StressTensor.Conservation (IsPlaneConserved IsHeadConserved tt_transverse head_conserved)
open Geometry.Color (kernel_primary kernel_traceless)

/-- Plane conservation for the chosen colored spectators. The two-point
transversality is purely kinematic. -/
theorem plane_conserved (hs : Smooth G) (he : Permutes G) (hr : G.IsReflectionPositive)
    (hp : G.IsPrimary (fun _ => Δ)) (hg : IsPolarized G) (l : ℕ → Fin 2) :
    IsPlaneConserved (kernel hg l) := by
  intro k m x p q h hx hp' hq A b
  let w : MixedWord := ⟨k, m, p, q, A, (head_separated_iff.mp h).1, hp', hq⟩
  have hsm := kernel_smooth hs hg l
  have htt := tt_transverse (kernel_primary hg hp l) (kernel_traceless hg l)
  refine vanishing_of_gram he hr hp (fun t => word l ∘ moving x hx b t) (word l w) ?_ ?_
  · simp only [action_moving hg]
    exact StressTensor.Conservation.Packet.action_slope hsm hx b w
  · simp only [gramSum_moving hg]
    exact StressTensor.Conservation.Packet.gram_limit hsm htt hx b

/-- Move an arbitrary differentiated point to the negative side by a
finite inversion and return by the primary transformation law. -/
theorem first_conserved (hs : Smooth G) (he : Permutes G) (hr : G.IsReflectionPositive)
    (hp : G.IsPrimary (fun _ => Δ)) (hg : IsPolarized G) (l : ℕ → Fin 2) :
    IsHeadConserved (kernel hg l) :=
  head_conserved (kernel_primary hg hp l) (kernel_smooth hs hg l) (kernel_traceless hg l)
    (plane_conserved hs he hr hp hg l)

end Conservation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
