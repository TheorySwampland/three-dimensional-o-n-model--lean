module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment.Tile

/-! Choose the odd moment after the desired loss exponent has
been fixed. A single interior precision controls all subcells and
every endpoint of the enclosing frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment

open MeasureTheory NonGaussian
open Bridge.Chain (see)
open Bridge.Chain.Adaptive (axisStep tile tiles)
open Twist.Row.Retain (Arrival)
open Twist.Row.Retain.Calm (Indexed domain state)
open Relative.Probe (frame base)
open Relative (duration duration_pos block)
open Twist.Row

variable {S : Arrival} {k i n m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {ρ C : ℝ} {b : Site}

def Grain (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (m : ℕ)
    (C : ℝ) (S : Arrival) (k : ℕ) : Prop :=
  ∀ {o i}, block o i ⊆ frame S.o k → ∀ b ∈ frame S.o k,
    see S.graph S.q S.a (S.P b) (fun r => Label.clock S.q (block o i) S.P r ^ m) ≤
      C * Relative.scale ν ρ m i * Relative.mass (law S) (block o i)

theorem grain (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hr : ρ < 3) (m : ℕ) :
    ∃ (M : ℕ) (C : ℝ), m ≤ M ∧ 2 ≤ M ∧ 0 < C ∧
      ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ S : Arrival, Intact S k →
        Retain.Weak.Interior ν (Retain.Calm.state S S.q) (frame S.o k) δ →
          Grain ν ρ M C S k := by
  obtain ⟨M,hM,hM',hm,hg⟩ := NearLeg.exists_order hr m
  obtain ⟨n,hn,hn'⟩ := Relative.exists_stride (ρ := ρ) (m := M) (sub_pos.mpr hg)
  obtain ⟨s⟩ := Relative.parameter hν hρ hr M n
  obtain ⟨C,hC⟩ := Relative.exists_ratio hν hn' (s.k+2) (3*Retain.Weak.coefficient s)
  have hc := hC.pos
  refine ⟨M,C*(8*C),hm,by omega,by positivity,fun k => ?_⟩
  obtain ⟨δ,hδ,hd,he⟩ := Retain.Weak.allowable hν s (5+k)
  refine ⟨δ,hδ,?_⟩
  intro T u h o i hb t ht
  let _ : ∀ t, IsFiniteMeasure (law T t) := u.finite
  have ha := Retain.Weak.rates s hν hρ u.flow h hM hd he
  have hf := ha.first hν hr hC (by omega) hn
  rw [u.power hb]
  exact (ha (8*C) (by linarith only [hc]) hf t ht).iterate hC (by omega) hn
    (by positivity) hb

theorem Grain.sum_cells (h : Grain ν ρ m C S k) (u : Intact S k)
    (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C) (hn : i+n = 5+k)
    (hb : b ∈ frame S.o k) :
    (∑ g ∈ tiles n, see S.graph S.q S.a (S.P b)
      (fun r => Label.clock S.q (tile (base S.o k) i g) S.P r ^ m)) ≤
      C * Relative.scale ν ρ m i * S.row k := by
  refine (Finset.sum_le_sum fun g hg => h (cell_inside hn _ hg) b hb).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (u.mass_cells hn)
    (mul_pos hC (Relative.scale_pos hν ρ m i)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment
end
