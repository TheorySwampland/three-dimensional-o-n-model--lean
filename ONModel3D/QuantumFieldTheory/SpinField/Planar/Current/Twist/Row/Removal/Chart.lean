module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Interval
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-! Apply the individual retention bounds entirely on the physical
periodic graph. The transfer to the field graph is exact on each
word. Only the chart count and the common table selection cost enter
the absolute constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal

open MeasureTheory NonGaussian Budget StatisticalMechanics PhaseDiagram Filter
open PhaseDiagram.Threshold (Side Cube)
open Surface (part Face events chart)
open Scaling.Thermal.Length
open Remote.Screen (ends)
open Weak (ghost erase)
open Region (position place)
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : Bridge.Graph I E} {q : I → ℝ} {a : I} {P : Site → I}
    {loc : I → Site} {loc' : Option I → Site} {b : Face}
    {S : Finset I} {h v : ℝ} {hh : 0 ≤ h}
    {χ : ℕ → ℝ} {η δ r τ K A : ℝ} {p k₀ k B N M l s t d : ℕ}
    {J : List Budget.Segment} {D : Budget.Segment → ℝ}

theorem product_pos (hD : ∀ e ∈ J, 0 < D e) (p : ℕ) :
    0 < ((J.drop p).map D).prod := by
  refine List.prod_pos fun y hy => ?_
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hy
  exact hD e ((List.drop_sublist p J).subset he)

/-- All ratios on the right are taken on the physical graph. -/
theorem chart_price (hq : 0 ≤ q) (hv : 0 ≤ v)
    (he : ∀ i, loc' (some i) = loc i)
    (hJ : Admissible χ η k₀ k B N J) (hr : 0 ≤ r) (hD : ∀ e ∈ J, 0 < D e)
    (hstep : ∀ i (hi : i < J.length), p ≤ i →
      let T := ((box (3*s)).filter (· ∈ part s N b)).image P
      let W := Height.mass Height.Experiment.law T (Bridge.ordinary G q a) r J
        (events (chart s b) loc K A δ M k J)
      W (i+1) ≤ ENNReal.ofReal (D J[i]) * W i) :
    Height.total Height.Experiment.law (ends P s (part s N b))
      (Bridge.ordinary (ghost G S hh) (erase*Source.table q v) (some a))
      (Height.weight r J (events (chart s b) loc' K A δ M k J)) ≤
      ENNReal.ofReal (((J.drop p).map D).prod *
        ((box (3*s)).card * Jump.mean G q P (box (3*s)) a)) := by
  let Y := (box (3*s)).filter (· ∈ part s N b)
  have hy : Y ⊆ box (3*s) := Finset.filter_subset ..
  rw [ENNReal.ofReal_mul (product_pos hD p).le]
  refine price_drop G P (Source.table_nonneg hq hv) hy (p := p) (d := D)
    (fun e he' => (hD e he').le) hJ hr ?_
  intro i hi hpi
  simp only [events,Erase.mass G S hh q v a P Y he J]
  exact hstep i hi hpi

theorem schedule_price (hl : 4 ≤ l) (ht : 1 ≤ t) (hs : (l+2)*t ≤ s)
    (hslide : Critical.slidingConstant * t ≤ s) (hhigh : 1 < Region.price l s)
    (hfit : (l+5)*t ≤ 2^d) (hd : ∀ e ∈ J, d ≤ e.u)
    (hJ : Admissible χ η k₀ k B N J) (hlay : Surface.Layout δ M k N s t J)
    (hA : 7 ≤ A) (hK : 2 ≤ K) (hr : 0 ≤ r) (hD : ∀ e ∈ J, 0 < D e)
    (hstep : ∀ᶠ P : Side in atTop, 2*(4*s+1) < P.val →
      ∀ (o x : Cube P) (q : Cube P → ℝ), Fresh (ball (4*s) o) q → x ∉ ball (3*s) o →
      ∀ (b : Face) (i : ℕ) (hi : i < J.length), p ≤ i →
      let T := ((box (3*s)).filter (· ∈ part s N b)).image (place o)
      let W := Height.mass Height.Experiment.law T (Bridge.ordinary (Region.graph P) q x)
        r J (events (chart s b) (position o) K A δ M k J)
      W (i+1) ≤ ENNReal.ofReal (D J[i]) * W i) :
    Region.price l s / Region.price l t ≤
      12644352 * Height.Wave.U δ M J * ((t:ℝ)/s) * (X betaChi s / X betaChi t) * ((J.drop p).map D).prod := by
  let Z := ((J.drop p).map D).prod
  have hZ : 0 < Z := product_pos hD p
  have hV : 0 < 64 * Surface.factor δ M J := mul_pos (by norm_num) (Surface.factor_pos ..)
  refine (price_ratio hl ht hs hslide hhigh hV (by positivity : 0 ≤ 2*6*Z) ?_).trans_eq ?_
  · filter_upwards [hstep] with Ω hω
    intro hsize o q hq _ x hx hm S _ h hh v hv _
    have h4 := Nat.mul_le_mul_right s hl
    have hP : 2*(4*s+1) < Ω.val := by omega
    let p' := position o
    let loc' (i : Option (Cube Ω)) := i.elim (p' x) p'
    have he' (i) : loc' (some i) = p' i := rfl
    have hy (i) (hi : i ∈ box (3*s)) : p' (place o i) = i :=
      Region.position_place (by omega : 2*(3*s) < Ω.val) o hi
    have hq' : Fresh (ball (4*s) o) q :=
      ⟨hq.1,hq.2.1,fun i hi => hq.2.2 _ (ball_mono o h4 hi)⟩
    have hx' : x ∉ ball (3*s) o :=
      fun hi => hx (ball_mono o (by omega : 3*s ≤ l*s) hi)
    have ho : p' x ∉ box (2*s) :=
      fun hi => hx' (Region.mem_iff.mpr (Critical.Cut.box_subset (by omega : 2*s ≤ 3*s) hi))
    have h6 := (Nat.mul_le_mul_right t (by omega : 6 ≤ l+2)).trans hs
    have hY : 0 < Z * ((box (3*s)).card * Jump.mean (Region.graph Ω) q (place o)
        (box (3*s)) x) := by
      rw [Pressure.box_card]
      positivity
    obtain ⟨u,hu,hcost⟩ := hlay.payment (S := S) (hf := hh) (a := r)
      (Q := Source.table q v) (μ := Height.Experiment.law)
      hA hK ht (by omega : 1 ≤ l+2) h6 hfit hd he' hy ho
      (Region.position_step (by omega : 2*(2*s+1) < Ω.val) o) hY
      (fun b => chart_price (b := b) (p := p) hq.1 hv.le he' hJ hr hD
        (hω hP o x q hq' hx' b))
    exact ⟨u,hu,by simpa only [mul_assoc] using hcost⟩
  · unfold Surface.factor Z
    ring

theorem cost_pos (τ : ℝ) (k : ℕ) (e : Budget.Segment) :
    0 < Long.cost (XY.freeState betaChi) τ k e := by
  have h := NonGaussian.Threshold.boxSum_pos NonGaussian.Threshold.free_at_chi
  exact mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.sqrt_pos.mpr (div_pos (h _) (h _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal
