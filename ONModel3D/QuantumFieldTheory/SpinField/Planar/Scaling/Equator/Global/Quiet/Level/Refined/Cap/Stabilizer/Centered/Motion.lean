module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Centered.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Stage

/-! The physical scale and disk modular motion preserve the even vacuum-free rows at all clipped times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered

open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate Translation)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (expect_apply Conjugation)
open Set Filter Metric
open scoped Topology InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {U V : Motion H} {B : VonNeumannAlgebra H}
    {Ω x z : H} {T : Translation H}

open Thermal.Dose.Transport.Physical (Stage disc scaling)
open Rigid.Special.Axis.Dilation (Speed)
open Critical
open Ward.Evolution (Supports row)
open Real (log)
variable {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P₀ : Set H}
    {J C : Conjugation H} {p' : ℝ → H →L[ℂ] H} {r : ℝ} {R : Spacing}
    (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    (b : Speed G T)
    (hs : Stage M D P₀ G.vacuum J C (scaling b) p')
    (hd : ∀ A, IsOpen A → M A = planeNet G.net A)
    (hu : U G.vacuum = G.vacuum)
    (hm : ∀ a : ℝ, conjugate U (planeNet G.net (ball 0 a)) = planeNet G.net (ball 0 a))
local notation "U₀" => unitary (standard u v)

theorem modular (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hu : U Ω = Ω) (he : conjugate U B = B) (t : ℝ) (x : H) :
    U (unitary (standard u v) t x) = unitary (standard u v) t (U x) := by
  have hh := congrArg (fun V : Motion H => V (U x)) (unitary_covariant u v he hu u v t)
  change _ = U (unitary (standard u v) t (U.symm (U x))) at hh
  rw [U.symm_apply_apply] at hh
  exact hh.symm

include hs hd hu hm in
theorem transport (R : Spacing) (r t : ℝ) (x : H) :
    U (Ward.Evolution.motion u v b R r t x) = Ward.Evolution.motion u v b R r t (U x) := by
  have he : ∀ a : ℝ, 0 < a → conjugate U (M (disc a)) = M (disc a) := by
    intro a _
    rw [hd (disc a) isOpen_ball]
    exact hm a
  have h := (hs.rigid U hu he).1
  change U (scaling b (log (1/R.val)) (U₀ t (scaling b (log (1/r)) x))) = scaling b (log (1/R.val)) (U₀ t (scaling b (log (1/r)) (U x)))
  rw [h,modular u v hu (hm 1),h]

include hs hd hu hm in
theorem even (h : Supports u v b R r) (hz : U z = z) (h0 : ⟪z,G.vacuum⟫_ℂ = 0)
    (hc : z ∈ (LinearMap.range (Row.quarter u v)).topologicalClosure) (t : ℝ) :
    U (row u v b h z t) = row u v b h z t ∧ ⟪row u v b h z t,G.vacuum⟫_ℂ = 0 := by
  unfold row
  rw [push_move u v _ _ hu (hm 1) (transport u v b hs hd hu hm R r _) hc,hz,push_vacuum u v _ _ hc,h0]
  exact ⟨rfl,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered
end
