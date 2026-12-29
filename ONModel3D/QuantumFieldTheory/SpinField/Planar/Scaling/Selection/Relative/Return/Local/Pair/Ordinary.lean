module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Ordinary.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Ordinary.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Closed

/-! The zero-order centered cubic fields have unit two-point Gram
matrix at large separation along the actual unit lattice axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Filter Reference MeasureTheory Meet.Reading Meet.Reading.Orbit Stress
open Meet.Reading.Orbit.Insertion (crop)
open Meet.Restart.Layer
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Low (Outer Setup)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular times)
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}

private theorem average_times (f g : regular v.fixed) :
    average v.fixed (times f g) = ⟪f.val,g.val⟫ := by
  change ⟪(unitTest v.estimates).val,(times f g).val⟫ = _
  rw [LocalTest.times_inner]
  have h : times f (unitTest v.estimates) = f :=
    (LocalTest.times_comm ..).trans (DFunLike.congr_fun (LocalTest.multiply_one v.estimates) f)
  rw [h]

private theorem translate_hilbert_norm (u : Site) (f : Hilbert v.q) :
    ‖translate v.homogeneous u f‖ = ‖f‖ :=
  LinearIsometry.norm_map (Lp.compMeasurePreservingₗᵢ ℝ (Reference.shift u)
    (shift_preserves v.homogeneous u)) f

private theorem crop_difference (f g : regular v.fixed) (n : ℕ) (u : Site) :
    |⟪f.val,translate v.homogeneous u g.val⟫ -
      ⟪(crop v.fixed n f).val,translate v.homogeneous u (crop v.fixed n g).val⟫| ≤
    ‖f.val-(crop v.fixed n f).val‖ * ‖g.val‖ + ‖f.val‖ * ‖g.val-(crop v.fixed n g).val‖ := by
  let L := translate v.homogeneous u
  let F := (crop v.fixed n f).val
  let G := (crop v.fixed n g).val
  change |⟪f.val,L g.val⟫ - ⟪F,L G⟫| ≤ _
  have he : ⟪f.val,L g.val⟫ - ⟪F,L G⟫ =
      ⟪f.val-F,L g.val⟫ + ⟪F,L (g.val-G)⟫ := by
    rw [map_sub,inner_sub_left,inner_sub_right]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [L,translate_hilbert_norm] using abs_real_inner_le_norm (f.val-F) (L g.val)
  refine (abs_real_inner_le_norm ..).trans ?_
  rw [show ‖L (g.val-G)‖ = ‖g.val-G‖ from translate_hilbert_norm _ _]
  exact mul_le_mul_of_nonneg_right (Pair.crop_norm f n) (norm_nonneg _)

private theorem limit_replace {f g err : ℕ → ℝ} {c : ℝ}
    (hg : Tendsto g atTop (𝓝 c)) (he : Tendsto err atTop (𝓝 0))
    (hf : ∀ᶠ n in atTop, |f n-g n| ≤ err n) : Tendsto f atTop (𝓝 c) := by
  have ha : Tendsto (fun n => |f n-g n|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hf he
  have hb : Tendsto (fun n => f n-g n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using ha)
  simpa only [sub_add_cancel,zero_add] using hb.add hg

private theorem weighted_bound {D U V a b c : ℝ} (hD : 0 ≤ D) (hc : D^3*c = 512)
    (h : |U-V| ≤ a*(c+b)+c*b) :
    |D^6*U-D^6*V| ≤ (D^3*a)*(512+D^3*b) + 512*(D^3*b) := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg hD _)]
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hD 6)).trans_eq ?_
  rw [← hc]
  ring

namespace Projection

open Pair

variable {s : Setup v r} {he : Outer v} {z : Level s he 3}
    (p : Projection z) (w : Letter.Period.Neutral s)

set_option maxHeartbeats 450000 in
theorem ordinary_pair (h : Vertex.Joint Q) (i j : Fin r) :
    Tendsto (fun n : ℕ => ((width m:ℝ)^6)^n *
      average v.fixed (times (p.ordinary w i) (shiftMap v.fixed v.homogeneous
        ((width m)^n • axisSite) (p.ordinary w j)))) atTop
      (𝓝 (if i = j then 1 else 0)) := by
  obtain ⟨α,hα⟩ := Annulus.gap v.system
  let δ := (α-3)/(2*α)
  have ha : 0 < α := (by norm_num : (0:ℝ) < 3).trans hα.1
  have hδ : 0 < δ := div_pos (sub_pos.mpr hα.1) (mul_pos zero_lt_two ha)
  have hδα : δ*α = (α-3)/2 := by
    dsimp [δ]
    field_simp [ha.ne']
  have hδ' : δ < 1 := by
    by_contra! hh
    have hm := mul_le_mul_of_nonneg_right hh ha.le
    rw [one_mul,hδα] at hm
    linarith only [hm,ha]
  have hdecay : 3+(δ-1)*α < 0 := by
    rw [sub_mul,hδα,one_mul]
    linarith only [hα.1]
  let D (n : ℕ) := (width m:ℝ)^n
  let u (n : ℕ) := (width m)^n • axisSite
  let N (n : ℕ) := cutoff δ (D n)
  have hwide : (1:ℝ) < width m := one_lt_two.trans v.wide
  have hD (n : ℕ) : 1 ≤ D n := one_le_pow₀ hwide.le
  have hpos (n : ℕ) : 0 < D n := zero_lt_one.trans_le (hD n)
  have hTop : Tendsto D atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hwide
  let R (n : ℕ) := aperture (D n) (hpos n)
  let X := p.ordinary w
  let C (k : Fin r) (n : ℕ) := crop v.fixed (N n) (X k)
  let f (k : Fin r) (n : ℕ) (y : ↥(box (N n)) → A) :=
    (source v.fixed).average (box (N n)) y (X k).val
  have htable (k : Fin r) (n : ℕ) : (C k n).val =
      (Hilbert.tests v.q).expand (box (N n)) (f k n) := by
    change (source v.fixed).localize (box (N n)) (X k).val = _
    rw [Sample.localize_apply]
    rfl
  let e (k : Fin r) (n : ℕ) :=
    ((Model.ball (N n)).val/(D n/8))^α * (2*‖(C k n).val‖) +
      (Fintype.card (ModeIndex Q Δ):ℝ) * ‖readings he (C k n) - readings he (X k)‖
  let E (k : Fin r) (n : ℕ) := D n^3 * e k n
  have hE (k : Fin r) : Tendsto (E k) atTop (𝓝 0) := by
    have hhigh := (cutoff_high hD hTop hδ.le ha.le hdecay).mul_const (2*‖(X k).val‖)
    rw [zero_mul] at hhigh
    have ht : Tendsto (fun n => D n^3 *
      (((Model.ball (N n)).val/(D n/8))^α * (2*‖(C k n).val‖))) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => ?_) (fun n => ?_) hhigh
      · exact mul_nonneg (pow_nonneg (hpos n).le _) (mul_nonneg
          (Real.rpow_nonneg (div_nonneg (Model.ball _).property.le (by positivity)) _)
          (mul_nonneg zero_le_two (norm_nonneg _)))
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (crop_norm (X k) (N n)) zero_le_two)
          (mul_nonneg (pow_nonneg (hpos n).le _)
            (Real.rpow_nonneg (div_nonneg (Model.ball _).property.le (by positivity)) _))
    have hlow : Tendsto (fun n => D n^3 * ‖readings he (C k n) - readings he (X k)‖)
        atTop (𝓝 0) := by
      refine cutoff_tail hD hTop hδ 3
        (F := fun n => ‖readings he (crop v.fixed n (X k)) - readings he (X k)‖)
        (fun _ => norm_nonneg _) ?_
      intro l
      obtain ⟨c,hc,hcut⟩ := crop_approximation (readings_controlled he) (X k) l
      exact ⟨c,hc,fun n => (norm_sub_rev ..).le.trans (hcut n)⟩
    have hsum := ht.add (hlow.const_mul (Fintype.card (ModeIndex Q Δ):ℝ))
    rw [mul_zero,add_zero] at hsum
    simpa only [E,e,mul_add,mul_left_comm (D _^3) (Fintype.card (ModeIndex Q Δ):ℝ)] using hsum
  let V (n : ℕ) := D n^6 *
    ⟪Vertex.insertion v.system h (s.vector i) 0 Vertex.unit,
      Vertex.insertion v.system h (s.vector j) (embed (u n)) Vertex.unit⟫
  let F (n : ℕ) := D n^6 * ⟪(C i n).val,translate v.homogeneous (u n) (C j n).val⟫
  have hV : Tendsto V atTop (𝓝 (if i = j then 1 else 0)) := insertion_limit s h i j
  have hF : Tendsto F atTop (𝓝 (if i = j then 1 else 0)) := by
    have ht := (hE i).mul ((hE j).const_add (512:ℝ))
    have ht' := (hE j).const_mul (512:ℝ)
    rw [add_zero,zero_mul] at ht
    rw [mul_zero] at ht'
    let B (n : ℕ) := E i n * (512+E j n) + 512*E j n
    have hB : Tendsto B atTop (𝓝 0) := by simpa only [add_zero] using ht.add ht'
    refine limit_replace (f := F) (g := V) (err := B) hV hB ?_
    filter_upwards [cutoff_fits hD hTop hδ.le hδ',hTop.eventually_ge_atTop 8] with n hfit hn
    have hR : 1 ≤ (R n).val := by change 1 ≤ D n/8; linarith only [hn]
    have hu : (N n:ℝ)+N n < ‖u n‖ := by
      change (N n:ℝ)+N n < ‖((width m)^n) • axisSite‖
      rw [norm_axis,Nat.cast_pow]
      change 2*((N n:ℝ)+1) ≤ D n/8 at hfit
      change (N n:ℝ)+N n < D n
      linarith only [hfit,hpos n]
    have hg : (R n).val+(R n).val < Critical.Interaction.radius (0-embed (u n)) := by
      simp only [zero_sub,Geometry.interaction_radius,Geometry.radius_neg,u,radius_axis,Nat.cast_pow]
      change D n/8+D n/8 < D n
      linarith only [hpos n]
    have hw := Transport.word_error p w hα h i j (htable i n) (htable j n)
      (u n) hu hR hfit hg
    have hword :
        |⟪(C i n).val,translate v.homogeneous (u n) (C j n).val⟫ -
          ⟪Vertex.insertion v.system h (s.vector i) 0 Vertex.unit,
            Vertex.insertion v.system h (s.vector j) (embed (u n)) Vertex.unit⟫| ≤
        e i n * (((R n).val^3)⁻¹ + e j n) + ((R n).val^3)⁻¹ * e j n := hw
    have hv : D n^3 * ((R n).val^3)⁻¹ = 512 := by
      change D n^3 * ((D n/8)^3)⁻¹ = 512
      field_simp [ne_of_gt (hpos n)]
      ring
    dsimp only [F,V,B,E]
    exact weighted_bound (D := D n) (a := e i n) (b := e j n) (c := ((R n).val^3)⁻¹)
      (U := ⟪(C i n).val,translate v.homogeneous (u n) (C j n).val⟫)
      (V := ⟪Vertex.insertion v.system h (s.vector i) 0 Vertex.unit,
        Vertex.insertion v.system h (s.vector j) (embed (u n)) Vertex.unit⟫)
      (hpos n).le hv hword
  let T (n : ℕ) := D n^6 * ⟪(X i).val,translate v.homogeneous (u n) (X j).val⟫
  have htail (k : Fin r) :
      Tendsto (fun n => D n^6 * ‖(X k).val - (C k n).val‖) atTop (𝓝 0) :=
    cutoff_tail hD hTop hδ 6
      (F := fun n => ‖(X k).val-(crop v.fixed n (X k)).val‖)
      (fun n => norm_nonneg _) (crop_hilbert_approximation (X k))
  have htail' := ((htail i).mul_const ‖(X j).val‖).add ((htail j).const_mul ‖(X i).val‖)
  rw [zero_mul,mul_zero,add_zero] at htail'
  have hT : Tendsto T atTop (𝓝 (if i = j then 1 else 0)) := by
    refine limit_replace (f := T) (g := F) hF htail' (Eventually.of_forall fun n => ?_)
    dsimp only [T,F]
    rw [← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg (hpos n).le 6)]
    refine (mul_le_mul_of_nonneg_left (crop_difference (X i) (X j) (N n) (u n))
      (pow_nonneg (hpos n).le 6)).trans_eq ?_
    change _ * (‖(X i).val - (C i n).val‖ * ‖(X j).val‖ +
      ‖(X i).val‖ * ‖(X j).val - (C j n).val‖) = _
    ring
  refine hT.congr (fun n => ?_)
  simp only [T,D,u,X,average_times,shiftMap_apply]
  rw [pow_right_comm (width m:ℝ) n 6]

end Projection
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
