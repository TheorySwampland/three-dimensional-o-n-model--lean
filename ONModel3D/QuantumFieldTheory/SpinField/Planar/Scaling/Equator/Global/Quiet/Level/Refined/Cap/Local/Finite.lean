module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Mass

/-! The two sides only need their own relative entropy domain.
The three ordinary gaps and all belt charges have already been
measured on the chart. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local

open Finset
open UniqueCFT.Entropy.PulseWord.Algebra
open Corner.Mix (Together Admissible)
open Refined.Valuation (Grid)
open Refined.Parity (Tested Far Within single)
open Belt (Nested)

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {I S O : Finset ι}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Finset ι → VonNeumannAlgebra H} {x y u v Ω : H} {wide : ι → ι → Prop}
    {P Q R : VonNeumannAlgebra H} {p : Grid ι} {f g l r : Finset ι → ℝ}

structure Rings (M : Finset ι → VonNeumannAlgebra H) (I S O : Finset ι) (Ω : H)
    (wide : ι → ι → Prop) (p : Grid ι) : Prop where
  nested : Nested M I S O
  ladder : Ladder (M I) (M S) (M O) Ω
  cyclic : Cyclic (M I) Ω
  near : Far wide p I Sᶜ
  far : Far wide p Oᶜ (S \ I)
  different : ∀ i, ¬wide i i
  wide_grid : ∀ i j, p.separated i j → wide i j

structure Probe (M : Finset ι → VonNeumannAlgebra H) (S : Finset ι) (x Ω : H)
    (wide : ι → ι → Prop) (f : Finset ι → ℝ) : Prop where
  tested : Tested M x Ω wide f
  within : Within M x Ω S

def Four (P : VonNeumannAlgebra H) (x y u v Ω : H) : Prop :=
  Together P x y u v ∧ Admissible P x Ω ∧ Admissible P y Ω ∧ Admissible P u Ω ∧ Admissible P v Ω

theorem Four.mono (h : Four P x y u v Ω) (hΩ : ‖Ω‖ = 1) (hQ : Q ≤ P) : Four Q x y u v Ω :=
  ⟨h.1.mono hQ,h.2.1.mono hΩ hQ,h.2.2.1.mono hΩ hQ,h.2.2.2.1.mono hΩ hQ,h.2.2.2.2.mono hΩ hQ⟩

namespace Rings

variable [TopologicalSpace.SeparableSpace H] (h : Rings M I S O Ω wide p)
    (a : Probe M S (ray Ω x) Ω wide f) (b : Probe M S (ray Ω y) Ω wide g)
    (c : Probe M S (ray Ω u) Ω wide l) (d : Probe M S (ray Ω v) Ω wide r)

include h a b c d

theorem inside (e : Four (M O) x y u v Ω) :
    ‖x‖^2 * single M (ray Ω x) Ω p f S + ‖y‖^2 * single M (ray Ω y) Ω p g S =
      ‖u‖^2 * single M (ray Ω u) Ω p l S + ‖v‖^2 * single M (ray Ω v) Ω p r S := by
  have m := (settings h.nested a.tested.base h.ladder h.cyclic).1
  have hr {z : H} {q : Finset ι → ℝ} (t : Probe M S z Ω wide q) :=
    (readings h.nested t.tested h.near h.far t.within).1
  have ht {z : H} {q : Finset ι → ℝ} (t : Probe M S (ray Ω z) Ω wide q) :=
    (ray_spec m.base.vacuum.unit z).input m t.tested (h.nested.paid t.tested h.near h.far t.within).1
  rw [hr a,hr b,hr c,hr d]
  have hray := ray_spec m.base.vacuum.unit
  rw [← (hray x).value,← (hray y).value,← (hray u).value,← (hray v).value]
  exact m.affine h.different h.wide_grid e.1
    (ht a e.2.1) (ht b e.2.2.1) (ht c e.2.2.2.1) (ht d e.2.2.2.2)

theorem outside (e : Four (M I).commutant x y u v Ω) :
    ‖x‖^2 * other (M S) (ray Ω x) Ω (single M (ray Ω x) Ω p f S) + ‖y‖^2 * other (M S) (ray Ω y) Ω (single M (ray Ω y) Ω p g S) =
      ‖u‖^2 * other (M S) (ray Ω u) Ω (single M (ray Ω u) Ω p l S) + ‖v‖^2 * other (M S) (ray Ω v) Ω (single M (ray Ω v) Ω p r S) := by
  have m := (settings h.nested a.tested.base h.ladder h.cyclic).2
  have hr {z : H} {q : Finset ι → ℝ} (t : Probe M S z Ω wide q) :=
    (readings h.nested t.tested h.near h.far t.within).2
  have ht {z : H} {q : Finset ι → ℝ} (t : Probe M S (ray Ω z) Ω wide q) :=
    (ray_spec m.base.vacuum.unit z).input m t.tested (paid_opposite h.ladder.first h.ladder.last t.tested.unit
      (h.nested.paid t.tested h.near h.far t.within).1)
  rw [hr a,hr b,hr c,hr d]
  have hray := ray_spec m.base.vacuum.unit
  rw [← (hray x).value,← (hray y).value,← (hray u).value,← (hray v).value]
  exact m.affine h.different h.wide_grid e.1
    (ht a e.2.1) (ht b e.2.2.1) (ht c e.2.2.2.1) (ht d e.2.2.2.2)

end Rings
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local
