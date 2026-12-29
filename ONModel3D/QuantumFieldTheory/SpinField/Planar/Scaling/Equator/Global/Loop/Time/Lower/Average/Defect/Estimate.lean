module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Room

/-! Uniform integer layout for a fixed physical rectangle and separated exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect

open Filter Set UniqueCFT.Entropy
open Duality (Inside Outside)
open scoped Topology

theorem eventually_layout (a b : ℂ) {δ : ℝ} (hδ : 0 < δ) (J : ℕ)
    (K : ℕ → ℝ) (hK : ∀ i, 0 ≤ K i) :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ᶠ κ : ℝ in 𝓝[>] 0,
      ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, ∀ᶠ r : ℝ in atTop,
        ∀ m : ℕ, κ*r/2 ≤ (m:ℝ) → (m:ℝ) ≤ κ*r →
          ∀ B E, Inside a b r B → Outside a b δ r E →
            ∃ g : Layout, g.Fits J K s₀ C M r m B E := by
  let x := 2*max 0 (b.re-a.re)
  let y := 2*max 0 (b.im-a.im)
  let e := δ/10
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨c,p,hp,hq₁,hq₂,hX,hY,hd,hu⟩ := exists_cell
    (show 0 ≤ x by dsimp [x]; positivity) (show 0 ≤ y by dsimp [y]; positivity) he
  have hd₀ : 0 < (c.width:ℝ) := by exact_mod_cast c.width_pos
  have hL₀ : 0 < (c.depth:ℝ) := by exact_mod_cast c.depth_pos
  have hG₁ : 0 < (c.xGap:ℝ) := by unfold Cell.xGap; have := c.q₂.pos; positivity
  have hG₂ : 0 < (c.yGap:ℝ) := by unfold Cell.yGap; have := c.q₁.pos; positivity
  let w := min (c.width:ℝ) (min c.depth (min c.xGap c.yGap))
  have hw : 0 < w := lt_min hd₀ (lt_min hL₀ (lt_min hG₁ hG₂))
  let a₀ := w*(p/2)
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  let j := 256*((J:ℝ)+1)
  have hj : 0 < j := by dsimp [j]; positivity
  let μ := min 1 (min (e/j) (a₀/j))
  have hμ : 0 < μ := lt_min one_pos (lt_min (div_pos he hj) (div_pos ha₀ hj))
  let price := K c.q₁.val
  have hprice : 0 ≤ price := hK _
  let ε := 1/(32*(price+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεcost : (10*price+2)*ε ≤ 1/2 := by
    dsimp [ε]
    rw [mul_one_div,div_le_iff₀ (show 0 < 32*(price+1) by positivity)]
    linarith only [hprice]
  have hεshort : 8*ε ≤ 1 := by
    dsimp [ε]
    rw [mul_one_div,div_le_iff₀ (show 0 < 32*(price+1) by positivity)]
    linarith only [hprice]
  obtain ⟨s₀,hs₀⟩ := exists_nat_gt ((c.depth:ℝ)*p+1)
  have hs₀' : 0 < s₀ := by
    exact_mod_cast (show 0 < (s₀:ℝ) by
      linarith only [hs₀, mul_nonneg hL₀.le hp.le])
  refine ⟨s₀,hs₀',?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (Iio_mem_nhds hμ)] with κ hκ hκμ
  change 0 < κ at hκ
  change κ < μ at hκμ
  have hκ₁ : κ ≤ 1 := hκμ.le.trans (min_le_left ..)
  have hκe : j*κ ≤ e := by
    have hb : κ ≤ e/j := hκμ.le.trans ((min_le_right ..).trans (min_le_left ..))
    simpa only [mul_comm] using (le_div_iff₀ hj).mp hb
  have hκa : j*κ < a₀ := by
    have hb : κ < a₀/j := hκμ.trans_le ((min_le_right ..).trans (min_le_right ..))
    simpa only [mul_comm] using (lt_div_iff₀ hj).mp hb
  have heJ : 64*(J:ℝ)*κ ≤ e := by dsimp [j] at hκe; nlinarith only [hκe,hκ]
  have heκ : κ ≤ e := by
    dsimp [j] at hκe
    nlinarith only [hκe,hκ,mul_nonneg (Nat.cast_nonneg J : 0 ≤ (J:ℝ)) hκ.le]
  have haJ : 32*(J:ℝ)*κ ≤ a₀ := by
    dsimp [j] at hκa
    nlinarith only [hκa,hκ,mul_nonneg (Nat.cast_nonneg J : 0 ≤ (J:ℝ)) hκ.le]
  have haκ : 100*κ < a₀ := by
    dsimp [j] at hκa
    nlinarith only [hκa,hκ,mul_nonneg (Nat.cast_nonneg J : 0 ≤ (J:ℝ)) hκ.le]
  let cost := 8*(c.depth:ℝ)*p+((c.height:ℝ)+c.width)*p+1
  have hcost : 0 < cost := by dsimp [cost]; positivity
  obtain ⟨C,hC⟩ := exists_nat_gt (2*cost/(ε*κ))
  have hC' : 0 < (C:ℝ) := (by positivity : 0 < 2*cost/(ε*κ)).trans hC
  have hCκ : 2*cost < (C:ℝ)*(ε*κ) := (div_lt_iff₀ (mul_pos hε hκ)).mp hC
  refine ⟨C,by exact_mod_cast hC',fun M => ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_scale (half_pos hp) (1:ℝ),
    eventually_floor_scale (by positivity : 0 ≤ (c.innerWidth:ℝ)) hX,
    eventually_floor_scale (by positivity : 0 ≤ (c.innerHeight:ℝ)) hY,
    eventually_scale he (12:ℝ), eventually_scale (half_pos ha₀) (2:ℝ),
    eventually_scale (half_pos hκ) (max (M:ℝ) (2*price)+1),
    eventually_scale (half_pos (mul_pos hε hκ)) ((M:ℝ)+2)] with
      r hr₁ hp₁ hDX hFY her har hm₁ hk₁
  have hr : 0 < r := by linarith only [hr₁]
  intro m hmr hrm B E hB hE
  let n₀ := ⌊p*r⌋₊
  have hn' : p*r/2 ≤ (n₀:ℝ) := by
    have h := Nat.lt_floor_add_one (p*r)
    linarith only [h,hp₁]
  have hn : 0 < n₀ := by exact_mod_cast (show 0 < (n₀:ℝ) by linarith only [hn',hp₁])
  let n : ℕ+ := ⟨n₀,hn⟩
  change p*r/2 ≤ (n.val:ℝ) at hn'
  change (x+e)*r ≤ (c.innerWidth:ℝ)*n.val at hDX
  change (y+e)*r ≤ (c.innerHeight:ℝ)*n.val at hFY
  have hnup : (n.val:ℝ) ≤ p*r := Nat.floor_le (by positivity)
  have hmlarge : (M:ℝ) ≤ m := by
    linarith only [hm₁,hmr,le_max_left (M:ℝ) (2*price)]
  have hmpos : 0 < m := by
    exact_mod_cast ((show 0 < κ*r/2 by positivity).trans_le hmr)
  have hkm : (M:ℝ)+2 ≤ ε*m := by
    have h := mul_le_mul_of_nonneg_left hmr hε.le
    linarith only [h,hk₁]
  let k₀ := ⌊ε*(m:ℝ)⌋₊
  have hkprec := Nat.lt_floor_add_one (ε*(m:ℝ))
  have hk' : ε*m ≤ 2*(k₀:ℝ) := by
    have hM : 0 ≤ (M:ℝ) := by positivity
    linarith only [hkprec,hkm,hM]
  have hk : 0 < k₀ := by
    exact_mod_cast (show 0 < (k₀:ℝ) by linarith only [hk',hkm,Nat.cast_nonneg (α := ℝ) M])
  let k : ℕ+ := ⟨k₀,hk⟩
  change ε*m ≤ 2*(k.val:ℝ) at hk'
  have hkup : (k.val:ℝ) ≤ ε*m := Nat.floor_le (by positivity)
  have hk8 : 8*(k.val:ℝ) ≤ m := by
    have h := mul_le_mul_of_nonneg_right hεshort (Nat.cast_nonneg (α := ℝ) m)
    linarith only [h,hkup]
  have hCr : cost*r ≤ C*(2*(k.val:ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hmr hε.le
    have h' : (ε*κ)*r ≤ 2*(2*(k.val:ℝ)) := by linarith only [h,hk']
    have hu₁ := mul_le_mul_of_nonneg_left h' hC'.le
    have hu₂ := mul_le_mul_of_nonneg_right hCκ.le hr.le
    linarith only [hu₁,hu₂]
  have lower (d : ℕ) (hwd : w ≤ d) : a₀*r ≤ (d:ℝ)*n.val := by
    have h := mul_le_mul_of_nonneg_left hn' hw.le
    have h' := mul_le_mul_of_nonneg_right hwd (Nat.cast_nonneg (α := ℝ) n.val)
    exact le_trans (by dsimp [a₀]; linarith only [h]) h'
  have hlowd := lower c.width (min_le_left ..)
  have hlowL := lower c.depth ((min_le_right ..).trans (min_le_left ..))
  have hlowX := lower c.xGap ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hlowY := lower c.yGap ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  have hxR : (32:ℝ)*J*m ≤ (c.xGap:ℝ)*n.val := by
    have h := mul_le_mul_of_nonneg_left hrm (show 0 ≤ (32:ℝ)*J by positivity)
    have h' := mul_le_mul_of_nonneg_right haJ hr.le
    linarith only [h,h',hlowX]
  have hyR : (32:ℝ)*J*m ≤ (c.yGap:ℝ)*n.val := by
    have h := mul_le_mul_of_nonneg_left hrm (show 0 ≤ (32:ℝ)*J by positivity)
    have h' := mul_le_mul_of_nonneg_right haJ hr.le
    linarith only [h,h',hlowY]
  have hL : (100:ℝ)*m < (c.depth:ℝ)*n.val := by
    have h := mul_le_mul_of_nonneg_left hrm (show 0 ≤ (100:ℝ) by norm_num)
    have h' := mul_lt_mul_of_pos_right haκ hr
    linarith only [h,h',hlowL]
  have hL' : c.depth*n.val ≤ ⌊r*s₀⌋₊ := by
    apply Nat.le_floor
    push_cast
    have h := mul_le_mul_of_nonneg_left hnup hL₀.le
    have h' := mul_le_mul_of_nonneg_right hs₀.le hr.le
    linarith only [h,h',hr]
  have hwk : 8*(k.val:ℝ)+2 ≤ (c.width:ℝ)*n.val := by
    have h := mul_le_mul_of_nonneg_right haκ.le hr.le
    linarith only [hk8,hrm,h,hlowd,har,mul_pos hκ hr]
  have hLup : (8:ℝ)*(c.depth:ℝ)*n.val ≤ cost*r := by
    have h := mul_le_mul_of_nonneg_left hnup (show 0 ≤ (8:ℝ)*c.depth by positivity)
    dsimp [cost]
    have h' : 0 ≤ ((c.height:ℝ)+c.width)*p*r := by positivity
    linarith only [h,h',hr]
  have hsup : (c.height:ℝ)*n.val+8*k.val+(c.width:ℝ)*n.val ≤ cost*r := by
    have h := mul_le_mul_of_nonneg_left hnup (show 0 ≤ (c.height:ℝ)+c.width by positivity)
    have h' := mul_le_mul_of_nonneg_right hκ₁ hr.le
    dsimp [cost]
    have h'' : 0 ≤ (8:ℝ)*c.depth*p*r := by positivity
    linarith only [h,h',h'',hk8,hrm]
  have hpay : price*((8:ℝ)*k.val+(2*k.val+1))+2*k.val ≤ m := by
    have h := mul_le_mul_of_nonneg_left hkup (show 0 ≤ 10*price+2 by positivity)
    have h' := mul_le_mul_of_nonneg_right hεcost (Nat.cast_nonneg (α := ℝ) m)
    linarith only [h,h',hm₁,hmr,le_max_right (M:ℝ) (2*price)]
  have hroom : (32:ℝ)*J*m+6 ≤ e*r := by
    have h := mul_le_mul_of_nonneg_left hrm (show 0 ≤ (32:ℝ)*J by positivity)
    have h' := mul_le_mul_of_nonneg_right heJ hr.le
    linarith only [h,h',her]
  have hd' : (c.width:ℝ)*n.val+2 ≤ r*(x+δ) := by
    have h := mul_le_mul_of_nonneg_left hnup hd₀.le
    have h' := mul_le_mul_of_nonneg_right hd hr.le
    have hδr : δ*r = 10*(e*r) := by dsimp [e]; ring
    linarith only [h,h',her,hδr]
  have hu' : (c.height:ℝ)*n.val+8*k.val+2 ≤ r*(y+δ) := by
    have h := mul_le_mul_of_nonneg_left hnup (show 0 ≤ (c.height:ℝ) by positivity)
    have h' := mul_le_mul_of_nonneg_right hu hr.le
    have h'' := mul_le_mul_of_nonneg_right heκ hr.le
    have hδr : δ*r = 10*(e*r) := by dsimp [e]; ring
    linarith only [h,h',h'',her,hδr,hk8,hrm]
  have hIX : 2*r*max 0 (b.re-a.re)+32*(J*m:ℕ)+6 ≤ ((c.innerWidth*n.val:ℕ):ℝ) := by
    push_cast
    change 2*r*max 0 (b.re-a.re)+32*(J*m:ℝ)+6 ≤ (c.innerWidth:ℝ)*n.val
    dsimp [x] at hDX
    linarith only [hroom,hDX]
  have hIY : 2*r*max 0 (b.im-a.im)+32*(J*m:ℕ)+6 ≤ ((c.innerHeight*n.val:ℕ):ℝ) := by
    push_cast
    change 2*r*max 0 (b.im-a.im)+32*(J*m:ℝ)+6 ≤ (c.innerHeight:ℝ)*n.val
    dsimp [y] at hFY
    linarith only [hroom,hFY]
  have hEX : ((c.width*n.val:ℕ):ℝ)+2 ≤ 2*r*(max 0 (b.re-a.re)+δ/2) := by
    push_cast
    dsimp [x] at hd'
    linarith only [hd']
  have hEY : ((c.height*n.val+8*k.val:ℕ):ℝ)+2 ≤ 2*r*(max 0 (b.im-a.im)+δ/2) := by
    push_cast
    dsimp [y] at hu'
    linarith only [hu']
  obtain ⟨shift,hi,ho⟩ := exists_shift hr hδ hB hE hIX hIY hEX hEY
  refine ⟨c.layout n k (J*m) shift, c.layout_fits n k shift hq₁ hq₂
    (by simpa only [← Nat.mul_assoc] using
      (show 32*J*m ≤ c.xGap*n.val by exact_mod_cast hxR))
    (by simpa only [← Nat.mul_assoc] using
      (show 32*J*m ≤ c.yGap*n.val by exact_mod_cast hyR)) hmpos (by exact_mod_cast hmlarge)
    (by exact_mod_cast (show (M:ℝ) ≤ 2*k.val by linarith only [hk',hkm]))
    (by exact_mod_cast hL) hL' ?_ ?_ ?_ (by exact_mod_cast hwk) hpay ?_ ?_⟩
  · have h : (C:ℝ)*(2*k.val) ≤ C*m := by
      apply mul_le_mul_of_nonneg_left _ hC'.le
      linarith only [hk8,Nat.cast_nonneg (α := ℝ) k.val]
    rw [← Nat.mul_assoc]
    exact_mod_cast hLup.trans (hCr.trans h)
  · rw [← Nat.mul_assoc]
    exact_mod_cast hLup.trans hCr
  · exact_mod_cast hsup.trans hCr
  · simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using hi
  · simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect
