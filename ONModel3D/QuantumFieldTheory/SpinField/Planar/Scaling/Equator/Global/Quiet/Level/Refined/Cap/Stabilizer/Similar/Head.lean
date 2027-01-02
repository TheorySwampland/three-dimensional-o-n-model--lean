module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Similar.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Head

/-! The front and rear centered terms in the annular formula are both covariant, including the subtraction at the empty region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar

open Set Metric
open Cap.Window (ring)
open Swap (Narrow)
open Refined.Cell (tile index Resolves algebra anchor anchor_mem envelope sheets wide)
open Refined.Congruence (Twins Tracks Pairs)
open UniqueCFT.Geometry.Wedge (Motion conjugate)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : Set ℂ → VonNeumannAlgebra H} {Ω x : H} {U : Motion H}
    {V A B : Set ℂ} {c d : ℂ} {b i o a a' α m u : ℝ} {k : ℕ}
    {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
    {D : ι → Set ℂ} {D' : ι' → Set ℂ}

local notation "T" => ring c i o
local notation "T'" => ring 0 (α*i) (α*o)
local notation "φ" => place α c

open UniqueCFT.Geometry.Wedge (conjugate_commutant)
open UniqueCFT.Entropy.PulseWord.Algebra (mutualInfo mutualInfo_conjugate)
variable {P Q R : VonNeumannAlgebra H}
    (hU : U Ω = Ω) (hα : 0 < α)
    (hc : ∀ A, IsOpen A → Bornology.IsBounded A →
      conjugate U (M A) = N ((fun z => α • (z-c)) '' A))
    (hx : ‖x‖ = 1) (hΩ : ‖Ω‖ = 1)

include hU hc hx hΩ in
theorem fixed :
    Window.head (conjugate U P) (conjugate U Q) (conjugate U R) N (U x) Ω =
      Window.head P Q R M x Ω := by
  have hm : conjugate U (M ∅) = N ∅ := by
    simpa only [image_empty] using hc ∅ isOpen_empty Bornology.isBounded_empty
  have hs (B D : VonNeumannAlgebra H) :
      mutualInfo Ω (conjugate U B) (conjugate U D) = mutualInfo Ω B D := by
    simpa only [hU] using mutualInfo_conjugate U hΩ B D
  have hh := reading U hx hU (M ∅)
  rw [hm] at hh
  simp only [Window.head,Local.rail,Swap.exterior hU hx,U.norm_map,hh,Belt.gaps,
    conjugate_commutant,hs]

include hα hc in
theorem carry (r : ℝ) : conjugate U (M (ball c r)) = N (ball 0 (α*r)) := by
  rw [hc (ball c r) isOpen_ball isBounded_ball]
  exact congrArg N (disk hα c r)

include hU hα hc hx hΩ

theorem head (b i o : ℝ) :
    Window.front N (U x) Ω 0 (α*b) (α*i) (α*o) = Window.front M x Ω c b i o := by
  rw [Window.front,Window.front,← carry hα hc i,← carry hα hc b,← carry hα hc o]
  exact fixed hU hc hx hΩ

theorem rear (b i o : ℝ) :
    Window.rear N (U x) Ω 0 (α*b) (α*i) (α*o) = Window.rear M x Ω c b i o := by
  rw [Window.rear,Window.rear,← carry hα hc o,← carry hα hc b,← carry hα hc i,
    conjugate_commutant,conjugate_commutant,conjugate_commutant]
  exact fixed hU hc hx hΩ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar
end
