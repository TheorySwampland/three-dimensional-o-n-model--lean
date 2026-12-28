module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment.Tile

/-! The two occurrences of a repeated mark use one translated
endpoint. Average on its own dyadic cell before summing over the
frame. The cell volume cancels the first-moment time unit. -/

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
open Charge.Tail (radius)

variable {S : Arrival} {k i : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {ρ C Z δ : ℝ} {o x : Site}

theorem axis_price (hν : IsFreeBoundaryState betaChi ν) (u : Intact S k)
    (h : Retain.Weak.Interior ν (Retain.Calm.state S S.q) (frame S.o k) δ)
    (hc : Relative.Column ν ρ 0 Z) (he : Retain.Weak.Budget ν ρ Z i δ)
    (hi : i ≤ k) (hb : block o i ⊆ frame S.o k) (hx : x ∈ block o i)
    (hx' : x ∈ box (3*2^k)) :
    Bridge.pairResponse S.graph S.q S.a (S.P (x + axisStep i)) (S.P x) ≤
      2048 * Z * NearLeg.width ν ρ i * Relative.due (Retain.Calm.state S S.q) (S.loc S.a)
        (Real.sqrt (S.q S.a)) (duration ν ρ i) (block o i) x := by
  have hf := u.shifted hi hx'
  have hdist : dist (x + axisStep i) x = (2:ℝ)^i := by
    rw [dist_eq_norm,add_sub_cancel_left,Bridge.Chain.Adaptive.axisStep_norm]
  have hr : radius (x + axisStep i - x) = 2^i := by
    have ht := (Charge.Tail.radius_sub (x + axisStep i) x).trans hdist
    exact_mod_cast ht
  rw [u.pair (hb hx) hf]
  have ha := Retain.Weak.average hν hc h hb hx (Real.sqrt_nonneg (S.q S.a)) (S.loc S.a)
    (by simpa using hdist.ge : (2:ℝ)^(i-0) ≤ dist (x + axisStep i) x)
    (by rw [hr]) he (h.pair x (hb hx) _ hf) (fun z hz => h.visit _ (hb hx) _ hf _ (hb hz))
  refine ha.trans_eq ?_
  have hw := NearLeg.width_pos hν ρ i
  unfold Relative.due duration
  field_simp

theorem cell_diagonal (hν : IsFreeBoundaryState betaChi ν) (u : Intact S k)
    (h : Retain.Weak.Interior ν (Retain.Calm.state S S.q) (frame S.o k) δ)
    (hc : Relative.Column ν ρ 0 Z) (he : Retain.Weak.Budget ν ρ Z i δ)
    (hZ : 0 < Z) (hp : Panel ν ρ 1 C S k) (hC : 1 ≤ C)
    (hi : i ≤ k) (hb : block o i ⊆ frame S.o k) :
    (∑ x ∈ block o i ∩ box (3*2^k),
      Bridge.pairResponse S.graph S.q S.a (S.P (x + axisStep i)) (S.P x)) ≤
      (2048 * Z * (3*C)) * NearLeg.width ν ρ i * Relative.mass (law S) (block o i) := by
  let _ : ∀ t, IsFiniteMeasure (law S t) := u.finite
  have hw := NearLeg.width_pos hν ρ i
  have hd := u.flow.due_sum hν hp.first hC hb
  refine (Finset.sum_le_sum (fun x hx =>
    axis_price hν u h hc he hi hb (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ hd)
    (by positivity : 0 ≤ 2048 * Z * NearLeg.width ν ρ i)).trans_eq (by ring)
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun x _ _ =>
    Relative.due_nonneg _ _ u.flow.radius (duration_pos hν ρ i).le _ x

theorem diagonal (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ)
    (hr : ρ < 3) (hC : 1 ≤ C) :
    ∃ L : ℝ, 0 < L ∧ ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ S : Arrival, Intact S k →
      Retain.Weak.Interior ν (Retain.Calm.state S S.q) (frame S.o k) δ →
      Panel ν ρ 1 C S k → ∀ i ≤ k, (∑ x ∈ box (3*2^k),
        Bridge.pairResponse S.graph S.q S.a (S.P (x + axisStep i)) (S.P x)) ≤
          L * NearLeg.width ν ρ i * S.row k := by
  obtain ⟨Z,hZ,hc⟩ := Relative.column hν hρ hr 0
  have hC' := zero_lt_one.trans_le hC
  refine ⟨2048 * Z * (3*C),by positivity,fun k => ?_⟩
  obtain ⟨δ,hδ,he⟩ := Retain.Weak.uniform k (Retain.Weak.Budget ν ρ Z)
    (Retain.Weak.budget hν ρ hZ)
  refine ⟨δ,hδ,?_⟩
  intro T u h hp i hi
  let n := 5+k-i
  have hn : i+n = 5+k := by unfold n; omega
  have hd : box (3*2^k) ⊆ block (base T.o k) (i+n) := by rw [hn]; exact u.inside
  rw [split_cells hd]
  have hw := NearLeg.width_pos hν ρ i
  refine (Finset.sum_le_sum (fun g hg =>
    cell_diagonal hν u h hc (he hδ le_rfl i hi) hZ hp hC hi (cell_inside hn T.o hg))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (u.mass_cells hn) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment
end
