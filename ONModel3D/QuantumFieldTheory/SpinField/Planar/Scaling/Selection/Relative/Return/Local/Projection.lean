module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Adjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Prepare

/-! The local posterior has commuting normalized projections on
every level through three, in its full formal series space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference Module MvPowerSeries
open Reference.Action Reference.Action.Series
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Inner Outer Setup)
open LocalTest (regular)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v} {z : Level s he d}

theorem Level.projection (z : Level s he d) (hd : d ≤ 3) (hi : Inner v) :
    Nonempty (Projection z) := by
  obtain ⟨U,G,h⟩ := energy_split hd he hi (high_absolute v he)
  obtain ⟨D,H,hD,_,hM⟩ := left_level s hd h
  exact z.prepare D H hD hM

section Linear

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R E : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] {D : ι → E →ₗ[R] R} {V : ι → E}

private theorem pin (h : ∀ i j, D i (V j) = if i = j then 1 else 0) (i : ι) :
    ∑ k, D k (V i) • V k = V i := by simp [h,ite_smul]

omit [DecidableEq ι] in
private theorem move {T : Module.End R E} {L : Matrix ι ι R}
    (hd : ∀ i x, D i (T x) = D i x + ∑ k, L i k * D k x)
    (hv : ∀ j, T (V j) = V j + ∑ k, L k j • V k) (x : E) :
    ∑ i, D i (T x) • V i = T (∑ i, D i x • V i) := by
  rw [map_sum]
  simp only [hd,hv,map_smul,add_smul,smul_add,Finset.sum_add_distrib]
  rw [add_right_inj]
  simp only [Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    by rw [mul_comm]

end Linear

namespace Projection

variable (p : Projection z)

def operator : Module.End (MvPowerSeries (Fin r) ℝ) (Series (Fin r) (regular v.fixed)) :=
  ∑ i, (p.row i).smulRight (z.column i)

theorem apply (x) : p.operator x = ∑ i, p.row i x • z.column i := by
  rw [operator,LinearMap.sum_apply]
  rfl

theorem column (i : EnergyIndex v d) : p.operator (z.column i) = z.column i := by
  rw [apply]
  exact pin p.exact_column i

theorem idem (x) : p.operator (p.operator x) = p.operator x := by
  rw [apply p x,map_sum]
  simp only [map_smul,p.column]

theorem commute (x) : p.operator (rescale s d x) = rescale s d (p.operator x) := by
  rw [apply,apply]
  exact move p.motion z.motion x

end Projection

theorem resolution (s : Setup v r) (he : Outer v) (hi : Inner v) :
    ∀ d : ℝ, d ≤ 3 → ∃ z : Level s he d, Nonempty (Projection z) := by
  intro d hd
  obtain ⟨z⟩ := level s he hi hd
  exact ⟨z,z.projection hd hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
