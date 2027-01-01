module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Head.Price
public import UniqueCFT.Entropy.Contact.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The fixed part of the one-sided form is affine, invariant
under the sign symmetry, and zero on the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Head

open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open Cap.Local (Ladder rail)
open Refined.Form (exterior)
open Corner.Mix (reading)
open Belt (Paid gaps)
open Cap.Window (head)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {P Q R B : VonNeumannAlgebra H}
    {U : Motion H} {Ω x : H} {Y : H →L[ℂ] H} {s : ℝ}

theorem affine [TopologicalSpace.SeparableSpace H] (w : Vacuum Ω) (l : Ladder P Q R Ω)
    (h : Paid Ω P Q R) (hl : R ≤ B) (hi : M ∅ ≤ P) (ho : Apart (M ∅) Q)
    (he : Approximable (M ∅)) :
    Blend.Affine B Ω (fun x => head P Q R M x Ω) := by
  constructor
  · intro x _ a ha
    simp only [head,rail,exterior,Read.Mix.value_smul _ _ ha,Corner.Mix.reading_smul _ _ _ ha,
      norm_smul,Complex.norm_real,Real.norm_of_nonneg ha.le,mul_pow]
    ring
  intro x y u v hx hy hu hv e
  have hr {z} (hz : Blend.Prepared B Ω z) :=
    l.ready w h (Window.localize hz hl)
  have h₁ := l.sum w (e.mono hl) (hr hx) (hr hy) (hr hu) (hr hv)
  have h₂ := Local.empty_sum l w.unit hi ho he (e.mono hl) (hr hx) (hr hy) (hr hu) (hr hv)
  dsimp only [head]
  linarith only [h₁,h₂]

theorem vacuum (hΩ : ‖Ω‖ = 1) : head P Q R M Ω Ω = 0 := by
  simp only [head,rail,exterior,Read.Mix.value_unit hΩ,hΩ,one_pow,one_mul,
    Blend.vacuum_reading _ hΩ,gaps]
  ring

theorem reading_fixed (hu : U Ω = Ω) (hp : conjugate U P = P) (hx : ‖x‖ = 1) :
    Corner.Mix.reading P (U x) Ω = Corner.Mix.reading P x Ω := by
  rw [Corner.Mix.reading_unit ((U.norm_map _).trans hx),Corner.Mix.reading_unit hx]
  simpa only [hp,hu] using Corner.Shape.cost_conjugate U P x Ω

theorem exterior_fixed (hu : U Ω = Ω) (hp : conjugate U P = P)
    (hq : conjugate U Q = Q) (hx : ‖x‖ = 1) :
    exterior P Q (U x) Ω = exterior P Q x Ω := by
  have hv : conjugate U (truncateRail Q P) = truncateRail Q P := by
    rw [truncateRail_eq,← conjugate_commutant,conjugate_join,← conjugate_commutant,hq,hp]
  rw [exterior,exterior,Read.Mix.value_unit ((U.norm_map _).trans hx),Read.Mix.value_unit hx,
    reading_fixed hu hp hx,reading_fixed hu hq hx,reading_fixed hu hv hx,
    ← mutualInfo_conjugate U hx P Q.commutant,← conjugate_commutant,hp,hq]

theorem fixed (hu : U Ω = Ω) (hp : conjugate U P = P) (hq : conjugate U Q = Q)
    (hr : conjugate U R = R) (hm : conjugate U (M ∅) = M ∅) (x : H) (hx : ‖x‖ = 1) :
    head P Q R M (U x) Ω = head P Q R M x Ω := by
  rw [head,head,rail,rail,exterior_fixed hu hp hq hx,exterior_fixed hu hq hr hx,
    exterior_fixed hu hp hr hx,reading_fixed hu hm hx,U.norm_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Head
end
