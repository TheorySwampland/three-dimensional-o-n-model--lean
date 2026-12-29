module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Integer

/-! Approximate the two physical lengths by one common pitch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect

open Filter
open scoped Topology

private theorem ceil_bounds {Q x e : ℝ} (hQ : 0 < Q) (hx : 0 ≤ x) (he : 0 < e)
    (hQe : 1 ≤ Q*e) :
    x+2*e ≤ (⌈Q*(x+2*e)⌉₊ : ℝ)/Q ∧ (⌈Q*(x+2*e)⌉₊ : ℝ)/Q ≤ x+3*e := by
  have hpos : 0 ≤ Q*(x+2*e) := by positivity
  refine ⟨(le_div_iff₀ hQ).mpr ?_, (div_le_iff₀ hQ).mpr ?_⟩
  · simpa only [mul_comm] using Nat.le_ceil (Q*(x+2*e))
  · linarith only [Nat.ceil_lt_add_one hpos,hQe]

theorem exists_cell {x y e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 < e) :
    ∃ (c : Cell) (p : ℝ), 0 < p ∧ 4 ≤ c.q₁.val ∧ 4 ≤ c.q₂.val ∧
      x+e < (c.innerWidth : ℝ)*p ∧ y+e < (c.innerHeight : ℝ)*p ∧
      (c.width : ℝ)*p ≤ x+3*e ∧ (c.height : ℝ)*p ≤ y+3*e := by
  obtain ⟨Q,hQ⟩ := exists_nat_gt (max (4/e) ((x+y+3*e)/e^2))
  have hQe : 4 < (Q:ℝ)*e := (div_lt_iff₀ he).mp ((le_max_left ..).trans_lt hQ)
  have hQee : x+y+3*e < (Q:ℝ)*e^2 :=
    (div_lt_iff₀ (by positivity : 0 < e^2)).mp ((le_max_right ..).trans_lt hQ)
  have hQpos : 0 < (Q:ℝ) := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn he.le)) (by linarith only [hQe])
  let q₁ := ⌈(Q:ℝ)*(y+2*e)⌉₊
  let q₂ := ⌈(Q:ℝ)*(x+2*e)⌉₊
  have hq₁' : (Q:ℝ)*(y+2*e) ≤ (q₁:ℝ) := Nat.le_ceil _
  have hq₂' : (Q:ℝ)*(x+2*e) ≤ (q₂:ℝ) := Nat.le_ceil _
  have hq₁ : 4 ≤ q₁ := by
    exact_mod_cast (show (4:ℝ) ≤ q₁ by linarith only [hQe,hq₁',mul_nonneg hQpos.le hy])
  have hq₂ : 4 ≤ q₂ := by
    exact_mod_cast (show (4:ℝ) ≤ q₂ by linarith only [hQe,hq₂',mul_nonneg hQpos.le hx])
  let c : Cell := ⟨⟨q₁,by omega⟩,⟨q₂,by omega⟩⟩
  have hpitch : 0 < (c.pitch : ℝ) := by exact_mod_cast c.pitch_pos
  let p := 1/((Q:ℝ)*c.pitch)
  have hp : 0 < p := by dsimp [p]; positivity
  have hwidth : (c.width : ℝ)*p = (q₂:ℝ)/Q := by
    simp only [Cell.width,Nat.cast_mul,p]
    change (c.pitch:ℝ)*q₂*(1/((Q:ℝ)*c.pitch)) = _
    field_simp
  have hheight : (c.height : ℝ)*p = (q₁:ℝ)/Q := by
    simp only [Cell.height,Nat.cast_mul,p]
    change (c.pitch:ℝ)*q₁*(1/((Q:ℝ)*c.pitch)) = _
    field_simp
  have hxb := ceil_bounds hQpos hx he (show 1 ≤ (Q:ℝ)*e by linarith only [hQe])
  have hyb := ceil_bounds hQpos hy he (show 1 ≤ (Q:ℝ)*e by linarith only [hQe])
  rw [← hwidth] at hxb
  rw [← hheight] at hyb
  have hxgap : ((q₁:ℝ)+1)*((c.xGap:ℝ)*p) = (c.width:ℝ)*p := by
    have hw : (q₁+1)*c.xGap = c.width := by
      calc
        _ = c.innerWidth+c.xGap := by
          change (q₁+1)*c.xGap = c.xGap*q₁+c.xGap
          ring
        _ = _ := c.width_eq
    have hw' : ((q₁:ℝ)+1)*(c.xGap:ℝ) = (c.width:ℝ) := by exact_mod_cast hw
    rw [← mul_assoc,hw']
  have hygap : ((q₂:ℝ)+1)*((c.yGap:ℝ)*p) = (c.height:ℝ)*p := by
    have hh : (q₂+1)*c.yGap = c.height := by
      calc
        _ = c.innerHeight+c.yGap := by
          change (q₂+1)*c.yGap = c.yGap*q₂+c.yGap
          ring
        _ = _ := c.height_eq
    have hh' : ((q₂:ℝ)+1)*(c.yGap:ℝ) = (c.height:ℝ) := by exact_mod_cast hh
    rw [← mul_assoc,hh']
  have hxg : (c.xGap:ℝ)*p < e := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (q₁:ℝ)+1 by positivity)
    rw [hxgap]
    have h := mul_le_mul_of_nonneg_right hq₁' he.le
    have hyQ : 0 ≤ (Q:ℝ)*y*e := by positivity
    nlinarith only [h,hQee,hxb.2,hy,he,hyQ]
  have hyg : (c.yGap:ℝ)*p < e := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (q₂:ℝ)+1 by positivity)
    rw [hygap]
    have h := mul_le_mul_of_nonneg_right hq₂' he.le
    have hxQ : 0 ≤ (Q:ℝ)*x*e := by positivity
    nlinarith only [h,hQee,hyb.2,hx,he,hxQ]
  have hwidth' : (c.innerWidth:ℝ)+(c.xGap:ℝ) = c.width := by exact_mod_cast c.width_eq
  have hheight' : (c.innerHeight:ℝ)+(c.yGap:ℝ) = c.height := by exact_mod_cast c.height_eq
  refine ⟨c,p,hp,hq₁,hq₂,?_,?_,hxb.2,hyb.2⟩
  · linarith only [hxb.1,hxg, congrArg (· * p) hwidth']
  · linarith only [hyb.1,hyg, congrArg (· * p) hheight']

theorem eventually_scale {p : ℝ} (hp : 0 < p) (v : ℝ) :
    ∀ᶠ r : ℝ in atTop, v ≤ p*r :=
  (eventually_ge_atTop (v/p)).mono fun _ hr => by
    simpa only [mul_comm] using (div_le_iff₀ hp).mp hr

theorem eventually_floor_scale {p c v : ℝ} (hc : 0 ≤ c) (h : v < c*p) :
    ∀ᶠ r : ℝ in atTop, v*r ≤ c*(⌊p*r⌋₊ : ℝ) := by
  filter_upwards [eventually_scale (sub_pos.mpr h) c] with r hr
  have := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (p*r)).le hc
  linarith only [hr,this]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect
