module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Physical

/-! To prove periodicity of every positive-energy trajectory it suffices to test polar-fixed vectors in a polar-invariant sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer

open Filter Set
open Real (exp)
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial unitRadial)
open scoped Topology InnerProductSpace ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {r t R d K : ℝ} {z x y : H} {X : ℝ → H}
    (h : Heats J l p) (f : Compatible J l p X)
local notation "A₀" => radial J l p
local notation "L₀" => Cone.inverse J l p
variable [CompleteSpace H] {E : StandardSubspace H}
local notation "U₀" => unitary E

open UniqueCFT.Geometry.Wedge (Translation)
open UniqueCFT.Modular.Inclusion (Ground)
open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (Stage Heated disc disk)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
variable {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}
    {P : Set H} {C : Conjugation H} {m : H →L[ℂ] H}
    (hs : Space G T V) (b : Speed G T) (hd : ∀ a, M (disc a) = disk G a)
    (S : Stage M D P G.vacuum J C l p) (q : Reading (M (disc 1)) G.vacuum J l p)
    (hh : Heated M D P C (unitRadial J l p) m)
    (hΩ : ‖G.vacuum‖ = 1)


variable {B : Submodule ℂ H}
open Twist (Moderate)

include hs b hd S hh hΩ f in
theorem extension (he : 0 < d) (ha : unitRadial J l p z = exp (-d) • z)
    (hz : z ∈ B) (hk : ∀ z ∈ B, J.act z ∈ B)
    (hi : ∀ r ∈ Ioo (0:ℝ) 1, J.act (X r) = X r)
    (hm : Moderate (trajectory J l p (standard q.disk.1 q.disk.2) X z))
    (ht : ∀ y ∈ B, J.act y = y → unitRadial J l p y = exp (-d) • y →
      Moderate (trajectory J l p (standard q.disk.1 q.disk.2) X y) →
      Periodic (trajectory J l p (standard q.disk.1 q.disk.2) X y)) :
    Periodic (trajectory J l p (standard q.disk.1 q.disk.2) X z) := by
  have hr := Filtered.real_mode S.heats ha
  have hj := Filtered.imag_mode S.heats ha
  have hx := admissible hs b hd S q hh hΩ he hr
  have hy := admissible hs b hd S q hh hΩ he hj
  have fx := Filtered.fixed J z
  have fy : J.act (Filtered.imag J z) = Filtered.imag J z := Filtered.fixed J _
  have hf (y : H) (h : J.act y = y) (t : ℝ) :
      J.act (unitary (standard q.disk.1 q.disk.2) (-t) y) =
        unitary (standard q.disk.1 q.disk.2) (-t) y := by
    rw [Cone.Probe.modular q,h]
  have hc (t : ℝ) : trajectory J l p (standard q.disk.1 q.disk.2) X z t =
      trajectory J l p (standard q.disk.1 q.disk.2) X (Filtered.real J z) t +
      conj Complex.I * trajectory J l p (standard q.disk.1 q.disk.2) X (Filtered.imag J z) t :=
    (congrArg (fun y => trajectory J l p (standard q.disk.1 q.disk.2) X y t)
      (Filtered.parts J z)).trans (hx.linear S.heats f hy Complex.I t)
  obtain ⟨h₁,h₂⟩ := moderate_parts (hx.curve S.heats f) (hy.curve S.heats f) hm
    (hx.fixed S.heats f hi (hf _ fx)) (hy.fixed S.heats f hi (hf _ fy)) hc
  have hb (y : H) (h : y ∈ B) : Filtered.real J y ∈ B := B.smul_mem _ (B.add_mem h (hk _ h))
  exact periodic_add h₁ h₂ hc (ht _ (hb _ hz) fx hr h₁)
    (ht _ (hb _ (B.smul_mem _ hz)) fy hj h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer
end
