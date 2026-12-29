module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Closing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Thread.Mask.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Thread

/-! The squared response of the interior as a sum of marked periodic paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Matrix
open Recovery.Plane.Balance.Heat.Board
open Thread (Four price)
open scoped Classical Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace Side

variable {X P : Type} [Fintype X] [Fintype P] (d : Double X) (n b k : ℕ)
    (e : P × P ≃ (Fin b → d.Ports n 1)) (w : Matrix P P ℝ)

def profile (U : Spins d n) (a c : ℕ) :=
  crossPair (withIdle (Still d n b k) (w ⊗ₖ w))
    (line d n b k e U a) (line d n b k e U c)

def fragment (U : Spins d n) (a c : ℕ) (z : (P × P) × (P × P)) :=
  piece d n U a c (stamps k (e z.1) (e z.2))

theorem profile_eq (U : Spins d n) (a c : ℕ) :
    profile d n b k e w U a c = Thread.sum w (fragment d n b k e U a c) :=
  crossWalk (k := k) (w ⊗ₖ w) (capMatrix d n) (sliceMatrix d n)
    (mark (step d n) U a) (mark (step d n) U c) e

/-- One term of the squared trace, retaining four independently chosen offsets. -/
def blockTrace (read : d.SpinTable n → d.SpinTable n → ℂ)
    (L : ℕ) (j r s t : ℤ) : ℂ :=
  let U := loaded d n read
  (profile d n b k e w U (early L j) (early L r) *
    (profile d n b k e w Uᵀ (late L j) (late L r))ᵀ *
    (profile d n b k e w Uᵀ (late L s) (late L t)).map (starRingEnd ℂ) *
    (profile d n b k e w U (early L s) (early L t))ᴴ).trace

/-- Each pair of y faces carries an independent copy of the same weight. -/
theorem blockTrace_eq (read : d.SpinTable n → d.SpinTable n → ℂ)
    {L m : ℕ} (hl : k+b+k+1 = 2*L)
    (h : m = k+b+k+1+(k+b+k+1)+(k+b+k+1+(k+b+k+1)))
    {j r s t : ℤ} (hj : j.natAbs < L) (hr : r.natAbs < L)
    (hs : s.natAbs < L) (ht : t.natAbs < L) :
    blockTrace d n b k e w read L j r s t =
      ∑ x : Four (P × P), ∑ y : Four (P × P), ((price w x * price w y : ℝ) : ℂ) *
        cycle d n (Thread.pattern k e h x y) (fun i => pulse d n read L j r s t i.val) := by
  simp only [blockTrace,profile_eq]
  rw [Thread.expand]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg (_ * ·) ?_
  exact piece_trace d n read hl h hj hr hs ht
    (stamps k (e (x.1.1.1,y.1.1.1)) (e (x.1.1.2,y.1.1.2)))
    (stamps k (e (x.1.2.1,y.1.2.1)) (e (x.1.2.2,y.1.2.2)))
    (stamps k (e (x.2.1.1,y.2.1.1)) (e (x.2.1.2,y.2.1.2)))
    (stamps k (e (x.2.2.1,y.2.2.1)) (e (x.2.2.2,y.2.2.2)))

theorem blockTrace_paths [eqX : DecidableEq X] (read : d.SpinTable n → d.SpinTable n → ℂ)
    {L m : ℕ} [NeZero m] (hl : k+b+k+1 = 2*L)
    (h : m = k+b+k+1+(k+b+k+1)+(k+b+k+1+(k+b+k+1)))
    {j r s t : ℤ} (hj : j.natAbs < L) (hr : r.natAbs < L)
    (hs : s.natAbs < L) (ht : t.natAbs < L) :
    blockTrace d n b k e w read L j r s t =
      ∑ x : Four (P × P), ∑ y : Four (P × P), ((price w x * price w y : ℝ) : ℂ) *
        ∑ U : Fin m → d.Tables n, (d.cycle n (Thread.pattern k e h x y) U : ℂ) *
          ∏ i, pulse d n read L j r s t i.val (U i) (U (i+1)) := by
  rw [show eqX = Classical.typeDecidableEq X from Subsingleton.elim _ _]
  rw [blockTrace_eq d n b k e w read hl h hj hr hs ht]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg (_ * ·) ?_
  exact cycle_eq d n (Thread.pattern k e h x y) (fun i => pulse d n read L j r s t i.val)

end Side

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
