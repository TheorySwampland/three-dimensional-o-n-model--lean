module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Collar.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Collar.Inside

/-! The two localized tests are related by the given physical inversion and share their quarter vector and common norm budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered.Collar

open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate mem_conjugate conjugate_commutant)
open Thermal.Dose.Transport.Physical
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Real (exp log)
open Set
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω x y z : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {K m : H →L[ℂ] H} {r d : ℝ}

variable (S : Stage M D P Ω J C l p)
    (h : Heated M D P C (unitRadial J l p) m)
    (q : Reading (M (disc 1)) Ω J l p)

local notation "A₁" => M (disc 1)

structure Pair (q : Reading (M (disc 1)) Ω J l p)
    (X : Row.self (M (disc 1))) (Y : Row.self (M (disc 1)).commutant)
    (z : H) (B ε : ℝ) : Prop where
  inside : X.val ∈ M (disc (1/2))
  outside : Y.val ∈ (M (disc 2)).commutant
  mirror : Y.val = J.push X.val
  centerX : expect Ω X.val = 0
  centerY : expect Ω Y.val = 0
  boundX : ‖X‖ ≤ B
  boundY : ‖Y‖ ≤ B
  equal : Row.opposite q.disk.1 q.disk.2 Y = Row.quarter q.disk.1 q.disk.2 X
  errorX : ‖Row.quarter q.disk.1 q.disk.2 X-z‖ ≤ ε
  errorY : ‖Row.opposite q.disk.1 q.disk.2 Y-z‖ ≤ ε

include S in
theorem assemble {B ε : ℝ} (X : Row.self A₁)
    (hx : X.val ∈ M (disc (1/2))) (h₀ : ⟪Row.quarter q.disk.1 q.disk.2 X,Ω⟫_ℂ = 0)
    (hb : ‖X‖ ≤ B) (he : ‖Row.quarter q.disk.1 q.disk.2 X-z‖ ≤ ε) :
    ∃ Y : Row.self (A₁).commutant, Pair (M := M) q X Y z B ε := by
  obtain ⟨Y,hy,hm,hn,hh,hv⟩ := mirror S q X hx
  exact ⟨Y,hx,hy,hm,(Quarter.vacuum_pair q.disk.1 q.disk.2 X.property.1).trans h₀,
    hv.trans h₀,hb,hn.trans hb,hh,he,by rw [hh]; exact he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered.Collar
end
