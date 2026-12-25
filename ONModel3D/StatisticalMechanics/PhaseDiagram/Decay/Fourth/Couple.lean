module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Near

/-! The property `Near` of the averages, summable/double.md section 两个小对. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open MeasureTheory Filter InnerProductSpace
open Infrared (scalarLaplace)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Laplacian

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ : (ℕ → ℝ) →ₗ[ℝ] ℝ}

/-- The normalizing factor of a shape. -/
def unitFactor (r : ℕ) (c e : ℝ) : ℝ := (c * e * (2*(r+1)+1)^6 + 1)⁻¹

theorem unitFactor_normal {A p c e : ℝ} {r : ℕ} (hc : 0 ≤ c) (he : 0 ≤ e) :
    (Shape.mk A p c e r (unitFactor r c e)).Normal := by
  have h : 0 ≤ c * e * (2*((r:ℝ)+1)+1)^6 := by positivity
  refine ⟨inv_pos.mpr (by positivity),?_⟩
  change (c * e * (2*((r:ℝ)+1)+1)^6 + 1)⁻¹ * _ ≤ 1
  rw [inv_mul_le_iff₀ (by positivity),mul_one]
  linarith

theorem norm_coord_large {a : Space} (ha : 1 ≤ ‖a‖) : ∃ l, (57/100:ℝ) ≤ |a l| := by
  by_contra h
  push Not at h
  have h1 : ‖a‖^2 = ∑ l, |a l|^2 := by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [Real.norm_eq_abs]
  have h2 (l : Fin 3) : |a l|^2 ≤ (57/100)^2 := pow_le_pow_left₀ (abs_nonneg _) (h l).le 2
  have h3 : ∑ l, |a l|^2 ≤ ∑ _l : Fin 3, ((57/100:ℝ))^2 := Finset.sum_le_sum fun l _ => h2 l
  rw [← h1,Fin.sum_const,nsmul_eq_mul] at h3
  norm_num at h3
  nlinarith

/-- Supports of sampled windows as distances of sites. -/
theorem sample_near {f : Space → ℝ} {a : Space} {k m : ℕ} (hm : m ≤ k)
    (hf : ∀ x, f x ≠ 0 → ‖x - a‖ ≤ (1/2)^m) :
    ∀ y ∈ (sample k f).support, dist y (fun l => ⌊(2:ℝ)^k * a l⌋) ≤ (2^(k-m)+1 : ℕ) := by
  intro y hy
  have h := hf _ (sample_support hy)
  refine (dist_pi_le_iff (by positivity)).mpr fun l => ?_
  have h1 := (PiLp.norm_apply_le (dyadic k y - a) l).trans h
  rw [PiLp.sub_apply,dyadic_apply,Real.norm_eq_abs] at h1
  have e4 : (2:ℝ)^k = 2^(k-m) * 2^m := by rw [← pow_add]; congr 1; omega
  have h2 : |(y l : ℝ) - 2^k * a l| ≤ 2^(k-m) := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2^k)
    rw [← abs_of_pos (by positivity : (0:ℝ) < 2^k),← abs_mul,abs_of_pos
      (by positivity : (0:ℝ) < 2^k),mul_sub,mul_div_cancel₀ _ (by positivity)] at this
    refine this.trans_eq ?_
    rw [e4,mul_assoc,← mul_pow]
    norm_num
  have f1 := Int.floor_le ((2:ℝ)^k * a l)
  have f2 := Int.lt_floor_add_one ((2:ℝ)^k * a l)
  rw [Int.dist_eq,abs_le]
  have h3 := abs_le.mp h2
  push_cast
  constructor <;> linarith

theorem scaled_split (I : Input β i j ν) (k : ℕ) (f g h l : Space → ℝ) :
    scaled i j I.symmetric k f g h l =
      (green i ν (sample k f) (sample k h) * green i ν (sample k g) (sample k l) +
        green i ν (sample k f) (sample k l) * green i ν (sample k g) (sample k h)) / 2 / 1024^k -
      ((∫ σ, field i (sample k f) σ * field j (sample k g) σ *
          (field i (sample k h) σ * field j (sample k l) σ) ∂ν.toMeasure) +
        ∫ σ, field i (sample k f) σ * field j (sample k g) σ *
          (field i (sample k l) σ * field j (sample k h) σ) ∂ν.toMeasure) / 2 / 1024^k := by
  have e (a b c d : Site →₀ ℝ) : (∫ σ, field i a σ * field i c σ * (field j b σ * field j d σ)
      ∂ν.toMeasure) = ∫ σ, field i a σ * field j b σ * (field i c σ * field j d σ) ∂ν.toMeasure :=
    integral_congr_ae (.of_forall fun σ => by ring)
  rw [scaled_apply,form,cross,cross,e,e]
  ring

theorem near (I : Input β i j ν) (hd : Divergent (deficit i j ν))
    (hΛ : IsAverage (deficit i j ν) Λ) : Near (averaged i j I.symmetric Λ) := by
  intro p g sp wg hp hg _
  obtain ⟨n1,C1,c1,p1,p2,p3,-⟩ := sp.uniform_stencil
  obtain ⟨n2,C2,c2,g1⟩ := wg.le_cube
  obtain ⟨K,C,hK,hC,hdist⟩ := exists_distant I
  let B := C1+C2+1
  have hB : 0 < B := by positivity
  let D1 : ℝ := B^2 * B^2 * (729 * 64^3 * C * 32^3) + 3 * B^2 * B^2 * 1024^3
  let D2 : ℝ := 1^2 * 1^2 * (729 * 64^3 * C * 32^3) + 3 * 4 * 1^2 * 1024^3
  have hD1 : 0 ≤ D1 := by positivity
  have hD2 : 0 ≤ D2 := by positivity
  refine ⟨K * (Real.sqrt D1 * Real.sqrt D2),
    fun m a hm4 ha _ q w sq q1 q2 q3 ww w1 w3 => ?_⟩
  obtain ⟨n3,C3,c3,r1,r2,r3,rd⟩ := sq.uniform_stencil
  obtain ⟨n4,C4,c4,w2⟩ := ww.le_cube
  -- the replacement of both Laplacians
  let n₀ := n1+n2+n3+n4
  let B' := B+C3+C4
  have hB' : 0 < B' := by positivity
  have lift {u : Space → ℝ} {c : ℝ} {r : ℕ} (hr : r ≤ n₀) (hc : c ≤ B')
      (hu : ∀ x, |u x| ≤ c * unitCube r x) (x : Space) : |u x| ≤ B' * unitCube n₀ x :=
    (hu x).trans (mul_le_mul hc (unitCube_mono hr x) (unitCube_nonneg _ _) hB'.le)
  have p1' := lift (by omega) (by simp only [B',B]; linarith) p1
  have g1' := lift (by omega) (by simp only [B',B]; linarith) g1
  have r1' := lift (by omega) (by simp only [B',B]; linarith) r1
  have w2' := lift (by omega) (by simp only [B',B]; linarith) w2
  have p3' := p3.mono (by omega : n1 ≤ n₀) (show C1 ≤ B' by simp only [B',B]; linarith) hB'.le
  have r3' := r3.mono (by omega : n3 ≤ n₀) (show C3 ≤ B' by simp only [B',B]; linarith) hB'.le
  let T : ℕ → ℝ := fun k => (green i ν (sample k (stencil k p)) (sample k (stencil k q)) *
      green i ν (sample k g) (sample k w) + green i ν (sample k (stencil k p)) (sample k w) *
        green i ν (sample k g) (sample k (stencil k q))) / 2 / 1024^k
  let J : ℕ → ℝ := fun k => ((∫ σ, field i (sample k (stencil k p)) σ * field j (sample k g) σ *
          (field i (sample k (stencil k q)) σ * field j (sample k w) σ) ∂ν.toMeasure) +
        ∫ σ, field i (sample k (stencil k p)) σ * field j (sample k g) σ *
          (field i (sample k w) σ * field j (sample k (stencil k q)) σ) ∂ν.toMeasure) / 2 / 1024^k
  have hsplit : averaged i j I.symmetric Λ (Δ p) g (Δ q) w = Λ T - Λ J := by
    rw [averaged_apply]
    refine (replace I.symmetric I.positive hd hΛ sp hB'.le (.const g1')
      (.const (lift (by omega) (by simp only [B',B]; linarith) r2)) (.const w2')).trans ?_
    have e1 : (Λ fun k => scaled i j I.symmetric k (stencil k p) g (Δ q) w) =
        Λ fun k => scaled i j I.symmetric k (Δ q) w (stencil k p) g :=
      congrArg Λ (funext fun k => (scaled_positive I.symmetric I.positive k).pair _ _ _ _)
    rw [e1]
    refine (replace I.symmetric I.positive hd hΛ sq hB'.le (.const w2') p3' (.const g1')).trans ?_
    rw [← map_sub]
    refine congrArg Λ (funext fun k => ?_)
    rw [(scaled_positive I.symmetric I.positive k).pair]
    exact scaled_split I k _ _ _ _
  -- the contractions
  obtain ⟨l,hl⟩ := norm_coord_large ha
  have small : (1/2:ℝ)^m ≤ 1/16 := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm4).trans_eq
    (by norm_num)
  have hT : Λ T = 0 := by
    let c : ℤ := if 0 ≤ a l then 1 else -1
    let v : Fin 3 → ℤ := Pi.single l c
    have hc : c = 1 ∨ c = -1 := by simp only [c]; split_ifs <;> simp
    have hca : (c:ℝ) * a l = |a l| := by
      simp only [c]
      split_ifs with h
      · rw [abs_of_nonneg h]; simp
      · rw [abs_of_neg (not_le.mp h)]; simp
    have hcc : |(c:ℝ)| = 1 := by rcases hc with h | h <;> simp [h]
    have hv : IsNormal v := by
      refine ⟨fun r => ?_,fun h => ?_,?_⟩
      · simp only [v,Pi.single_apply]
        split_ifs
        · rcases hc with h | h <;> simp [h]
        · simp
      · have := congrFun h l
        simp only [v,Pi.single_eq_same,Pi.zero_apply] at this
        rcases hc with h | h <;> simp [h] at this
      · obtain ⟨r,hr⟩ := exists_ne l
        exact ⟨r,Pi.single_eq_of_ne hr _⟩
    have hh (x : Space) : height v x = c * x l := by
      rw [height,Finset.sum_eq_single l (fun r _ hr => by
        simp only [v,Pi.single_eq_of_ne hr,Int.cast_zero,zero_mul]) (by simp)]
      simp only [v,Pi.single_eq_same]
    have low {x : Space} (hx : ‖x‖ ≤ 1/8) : height v x ≤ 1/8 := by
      rw [hh]
      refine (le_abs_self _).trans ?_
      rw [abs_mul,hcc,one_mul]
      exact (PiLp.norm_apply_le x l).trans hx
    have up {x : Space} (hx : ‖x - a‖ ≤ (1/2)^m) : 1/2 ≤ height v x := by
      rw [hh]
      have h1 := (PiLp.norm_apply_le (x-a) l).trans (hx.trans small)
      rw [PiLp.sub_apply,Real.norm_eq_abs,← one_mul |x l - a l|,← hcc,← abs_mul,mul_sub,hca] at h1
      have := (abs_le.mp h1).1
      linarith
    obtain ⟨n,hn,M,hM,hpl⟩ := exists_plane hv (by norm_num : (1/8:ℝ) < 1/2) n₀
    obtain ⟨Q,hQ,hcon⟩ := contract I M hB'
    have hev : ∀ᶠ k in atTop, |T k| ≤ Q * |shell i j ν (k-M)| := by
      filter_upwards [eventually_ge_atTop (M+2),sample_stencil sp,sample_stencil sq,p3',r3']
        with k hk ep eq bp bq
      obtain ⟨m',hm',hsep⟩ := hpl k (by omega)
      have h0 : n₀ ≤ k := by omega
      have t2 : (2:ℤ) ≤ 2^(k-M) := by
        calc (2:ℤ) = 2^1 := rfl
          _ ≤ 2^(k-M) := pow_le_pow_right₀ (by norm_num) (by omega)
      have iP := inside_sample (n := n) hB'.le h0 hM hm' p1'
      have iQ := inside_sample (n := n) hB'.le h0 hM hm' r1'
      have iG := inside_sample (n := n) hB'.le h0 hM hm' g1'
      have iW := inside_sample (n := n) hB'.le h0 hM hm' w2'
      have sup {A : Site → Prop} {c : ℝ} {u : Site →₀ ℝ} (hu : ∀ x ∈ u.support, A x) :
          ∀ x ∈ (c•u).support, A x := fun x hx => hu x (Finsupp.support_smul hx)
      have sides : (Below n (m'-2^(k-M)) (sample k p) ∨ Above n (m'+2^(k-M)) (sample k p)) ∧
          (Below n (m'-2^(k-M)) (sample k q) ∨ Above n (m'+2^(k-M)) (sample k q)) ∧
          ((Below n m' (sample k (stencil k p)) ∧ Below n m' (sample k g) ∧
            Above n m' (sample k (stencil k q)) ∧ Above n m' (sample k w)) ∨
          (Above n m' (sample k (stencil k p)) ∧ Above n m' (sample k g) ∧
            Below n m' (sample k (stencil k q)) ∧ Below n m' (sample k w))) := by
        rw [ep,eq]
        rcases hsep with ⟨hU,hL⟩ | ⟨hU,hL⟩
        · have sP : Below n (m'-2^(k-M)) (sample k p) := fun x hx =>
            hL x (low (hp _ (sample_support hx)))
          have sQ : Above n (m'+2^(k-M)) (sample k q) := fun x hx =>
            hU x (up (q3 _ (sample_support hx)))
          exact ⟨.inl sP,.inr sQ,.inl ⟨sup (sP.laplace t2),
            fun x hx => (hL x (low (hg _ (sample_support hx)))).trans (by linarith),
            sup (sQ.laplace t2),
            fun x hx => (hU x (up (w3 _ (sample_support hx)))).trans' (by linarith)⟩⟩
        · have sP : Above n (m'+2^(k-M)) (sample k p) := fun x hx =>
            hL x (low (hp _ (sample_support hx)))
          have sQ : Below n (m'-2^(k-M)) (sample k q) := fun x hx =>
            hU x (up (q3 _ (sample_support hx)))
          exact ⟨.inr sP,.inl sQ,.inr ⟨sup (sP.laplace t2),
            fun x hx => (hL x (low (hg _ (sample_support hx)))).trans' (by linarith),
            sup (sQ.laplace t2),
            fun x hx => (hU x (up (w3 _ (sample_support hx)))).trans (by linarith)⟩⟩
      obtain ⟨dP,dQ,hs⟩ := sides
      have sP : Starred i j ν n m' k M B' (sample k (stencil k p)) := by
        rw [ep]; exact star_cost I hn hB' (by omega) iP dP
      have sQ : Starred i j ν n m' k M B' (sample k (stencil k q)) := by
        rw [eq]; exact star_cost I hn hB' (by omega) iQ dQ
      have h := hcon k hk n m' _ _ _ _ hs sP sQ iG iW
      have hn0 := I.shell_nonneg (k := k-M) (by omega)
      simp only [T]
      rw [abs_div,abs_div,abs_two,abs_of_pos (by positivity : (0:ℝ) < 1024^k),abs_of_nonneg hn0,
        div_le_iff₀ (by positivity)]
      have h2 := abs_add_le (green i ν (sample k (stencil k p)) (sample k (stencil k q)) *
        green i ν (sample k g) (sample k w)) (green i ν (sample k (stencil k p)) (sample k w) *
          green i ν (sample k g) (sample k (stencil k q)))
      have h3 : 0 ≤ Q * 1024^k * shell i j ν (k-M) := by positivity
      linarith
    refine hΛ.summable _ ?_
    have hsum : Summable fun k => Q * |shell i j ν (k-M)| := by
      refine Summable.mul_left Q ((summable_nat_add_iff M).mp ?_)
      simpa only [Nat.add_sub_cancel] using I.energy.abs
    refine Summable.of_norm_bounded_eventually_nat hsum (hev.mono fun k hk => ?_)
    rwa [Real.norm_eq_abs,abs_abs]
  -- the connected part
  obtain ⟨ma,la⟩ := cost_average I hd hΛ 3 3
  obtain ⟨mb,lb⟩ := cost_average I hd hΛ m 3
  have hdn (k : ℕ) := deficit_nonneg I.positive k
  let E := K * (Real.sqrt D1 * Real.sqrt D2) * (1/8)^m * Real.sqrt ((1/2)^m)
  have hE : 0 ≤ E := by positivity
  have hJ : ∀ᶠ k in atTop, |J k| ≤ E * (Real.sqrt (|shell i j ν (k-3)| + deficit i j ν (k-3+3)) *
      Real.sqrt (|shell i j ν (k-m)| + deficit i j ν (k-m+3))) := by
    filter_upwards [eventually_ge_atTop (m+4),sample_stencil sp,sample_stencil sq,p3,
      rd 1 one_pos] with k hk ep eq bp bq
    have cube_le (c : ℝ) (hc : 0 ≤ c) (r : ℕ) (x : Space) : c * unitCube r x ≤ c := by
      refine mul_le_of_le_one_right hc ?_
      unfold unitCube
      split_ifs <;> simp
    have sample_abs {f : Space → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ x, |f x| ≤ c) (y : Site) :
        |sample k f y| ≤ c := by
      rw [sample_apply]
      split_ifs
      · exact hf _
      · rwa [abs_zero]
    let s : Shape := ⟨-(4:ℝ)^k,B,B,B,2^(k-3),unitFactor (2^(k-3)) B B⟩
    let s' : Shape := ⟨-(4:ℝ)^k,1,2*4^m,1,2^(k-m)+1,unitFactor (2^(k-m)+1) (2*4^m) 1⟩
    have near0 {f : Space → ℝ} (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/8) :
        ∀ y ∈ (sample k f).support, dist y 0 ≤ (2^(k-3) : ℕ) := by
      intro y hy
      have h := hf _ (sample_support hy)
      refine (dist_pi_le_iff (by positivity)).mpr fun r => ?_
      have h1 := (PiLp.norm_apply_le (dyadic k y) r).trans h
      rw [dyadic_apply,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^k),
        div_le_iff₀ (by positivity)] at h1
      rw [Int.dist_eq,Pi.zero_apply,Int.cast_zero,sub_zero]
      refine h1.trans_eq ?_
      have e3 : (2:ℝ)^k = 2^(k-3) * 2^3 := by rw [← pow_add]; congr 1; omega
      push_cast
      rw [e3]
      ring
    have fit : s.Fits 0 (sample k p) (sample k g) := by
      refine ⟨near0 hp,near0 hg,sample_abs hB.le fun x => ?_,?_,sample_abs hB.le fun x => ?_⟩
      · exact (p1 x).trans ((cube_le _ c1 _ _).trans (by simp only [s,B]; linarith))
      · change ∀ y, |((-(4:ℝ)^k) • scalarLaplace (sample k p)) y| ≤ B
        rw [← ep]
        exact sample_abs hB.le fun x => (bp x).trans ((cube_le _ c1 _ _).trans
          (by simp only [B]; linarith))
      · exact (g1 x).trans ((cube_le _ c2 _ _).trans (by simp only [s,B]; linarith))
    have h4m : (1:ℝ) ≤ 4^m := one_le_pow₀ (by norm_num)
    have fit' : s'.Fits (fun l => ⌊(2:ℝ)^k * a l⌋) (sample k q) (sample k w) := by
      refine ⟨sample_near (by omega) q3,sample_near (by omega) w3,sample_abs zero_le_one q1,?_,
        sample_abs zero_le_one w1⟩
      change ∀ y, |((-(4:ℝ)^k) • scalarLaplace (sample k q)) y| ≤ 2*4^m
      rw [← eq]
      refine sample_abs (by positivity) fun x => ?_
      have b1 := (bq x).trans (cube_le 1 zero_le_one _ _)
      have b2 : stencil k q x = (Δ q) x - ((Δ q) x - stencil k q x) := by ring
      rw [b2]
      refine (abs_sub _ _).trans ?_
      have b3 : |(Δ q) x - stencil k q x| ≤ 1 := b1
      linarith [q2 x]
    have hdst : ((2^(k-3+2) : ℕ) : ℝ) ≤ dist (0 : Site) (fun l => ⌊(2:ℝ)^k * a l⌋) := by
      refine le_trans ?_ (dist_le_pi_dist (0 : Site) _ l)
      rw [Int.dist_eq,Pi.zero_apply,Int.cast_zero,zero_sub,abs_neg]
      have f1 := Int.floor_le ((2:ℝ)^k * a l)
      have f2 := Int.lt_floor_add_one ((2:ℝ)^k * a l)
      have f3 : (2:ℝ)^k * |a l| - 1 ≤ |((⌊(2:ℝ)^k * a l⌋ : ℤ) : ℝ)| := by
        have h1 : |(2:ℝ)^k * a l| = 2^k * |a l| := by
          rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^k)]
        have h2 := abs_sub_abs_le_abs_sub ((2:ℝ)^k * a l) ((⌊(2:ℝ)^k * a l⌋ : ℤ) : ℝ)
        have h3 : |(2:ℝ)^k * a l - ((⌊(2:ℝ)^k * a l⌋ : ℤ) : ℝ)| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith
        linarith
      have e3 : (2:ℝ)^k = 2 * 2^(k-3+2) := by rw [← pow_succ']; congr 1; omega
      have h16 : (8:ℝ) ≤ 2^(k-3+2) := by
        calc (8:ℝ) = 2^3 := by norm_num
          _ ≤ 2^(k-3+2) := pow_le_pow_right₀ one_le_two (by omega)
      push_cast
      rw [e3] at f3
      have := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 2 * 2^(k-3+2))
      rw [e3]
      linarith
    have hh := hdist s s' (k-3) (k-m) _ _ _ _ _ (by omega) (by omega)
      (unitFactor_normal hB.le hB.le) (unitFactor_normal (by positivity) zero_le_one)
      le_rfl le_rfl hB one_pos hB.le (by simp only [s']; positivity) hB one_pos fit fit' hdst
    have sqa : (-(4:ℝ)^k)^2 = 16^k := by
      rw [neg_sq,← pow_mul,mul_comm,pow_mul]
      norm_num
    have r1 := rawCost_le I hC.le (s := s) (q := k-3) (m := 3) (S := B^2) (by omega)
      (by change (-(4:ℝ)^k)^2 = _; rw [sqa]; congr 1; omega)
      (by change B^2 ≤ _; nlinarith [sq_nonneg B]) (sq_nonneg B)
    have r2 := rawCost_le I hC.le (s := s') (q := k-m) (m := m) (S := 4) (by omega)
      (by change (-(4:ℝ)^k)^2 = _; rw [sqa]; congr 1; omega)
      (by
        change (2*(4:ℝ)^m)^2 ≤ _
        rw [mul_pow,← pow_mul,mul_comm m,pow_mul]
        norm_num
        linarith) (by norm_num)
    let x := |shell i j ν (k-3)| + deficit i j ν (k-3+3)
    let y := |shell i j ν (k-m)| + deficit i j ν (k-m+3)
    have hx : 0 ≤ x := add_nonneg (abs_nonneg _) (hdn _)
    have hy : 0 ≤ y := add_nonneg (abs_nonneg _) (hdn _)
    have r2n := rawCost_nonneg I hC.le s' (q := k-m) (by omega)
    have hroot : Real.sqrt (rawCost i j ν C s (k-3) * (rawCost i j ν C s' (k-m) *
        (2^(k-m)/2^(k-3)))) ≤ 1024^k * ((1/8)^m * Real.sqrt ((1/2)^m)) *
          ((Real.sqrt D1 * Real.sqrt x) * (Real.sqrt D2 * Real.sqrt y)) := by
      rw [← Real.sqrt_mul hD1,← Real.sqrt_mul hD2]
      refine (Real.sqrt_le_sqrt ?_).trans (gain_eq (k := k) (m := m) (by omega) (by omega)
        (D1*x) (D2*y) (mul_nonneg hD1 hx) (mul_nonneg hD2 hy))
      exact mul_le_mul r1 (mul_le_mul_of_nonneg_right r2 (by positivity)) (by positivity)
        (by positivity)
    have hfin := mul_le_mul_of_nonneg_left hroot hK
    have j1 := hh.1.trans hfin
    have j2 := hh.2.trans hfin
    simp only [J]
    rw [abs_div,abs_div,abs_two,abs_of_pos (by positivity : (0:ℝ) < 1024^k),
      div_le_iff₀ (by positivity),ep,eq]
    have h2 := abs_add_le (∫ σ, field i (s.amplitude • scalarLaplace (sample k p)) σ *
      field j (sample k g) σ * (field i (s'.amplitude • scalarLaplace (sample k q)) σ *
        field j (sample k w) σ) ∂ν.toMeasure) (∫ σ, field i (s.amplitude • scalarLaplace
          (sample k p)) σ * field j (sample k g) σ * (field i (sample k w) σ *
            field j (s'.amplitude • scalarLaplace (sample k q)) σ) ∂ν.toMeasure)
    refine (div_le_div_of_nonneg_right (h2.trans (add_le_add j1 j2)) zero_le_two).trans_eq ?_
    simp only [E,x,y]
    ring
  have hJm : Mild (deficit i j ν) J := by
    refine .of_eventually hd ((ma.add mb).smul E) (hJ.mono fun k hk => hk.trans ?_)
    have hx : 0 ≤ |shell i j ν (k-3)| + deficit i j ν (k-3+3) := add_nonneg (abs_nonneg _) (hdn _)
    have hy : 0 ≤ |shell i j ν (k-m)| + deficit i j ν (k-m+3) := add_nonneg (abs_nonneg _) (hdn _)
    rw [Pi.smul_apply,smul_eq_mul,Pi.add_apply,abs_of_nonneg (mul_nonneg hE (add_nonneg hx hy))]
    refine mul_le_mul_of_nonneg_left ?_ hE
    have h2 := two_mul_le_add_sq (Real.sqrt (|shell i j ν (k-3)| + deficit i j ν (k-3+3)))
      (Real.sqrt (|shell i j ν (k-m)| + deficit i j ν (k-m+3)))
    rw [Real.sq_sqrt hx,Real.sq_sqrt hy] at h2
    have := mul_nonneg (Real.sqrt_nonneg (|shell i j ν (k-3)| + deficit i j ν (k-3+3)))
      (Real.sqrt_nonneg (|shell i j ν (k-m)| + deficit i j ν (k-m+3)))
    linarith
  have hfinal := hΛ.cauchy hJm (ma.smul (E^2)) mb
    (fun k => mul_nonneg (sq_nonneg E) (add_nonneg (abs_nonneg _) (hdn _)))
    (fun k => add_nonneg (abs_nonneg _) (hdn _)) (hJ.mono fun k hk => by
      rw [Pi.smul_apply,smul_eq_mul,Real.sqrt_mul (sq_nonneg E),Real.sqrt_sq hE,mul_assoc]
      exact hk)
  rw [map_smul,la,lb,smul_eq_mul,mul_one,Real.sqrt_sq hE,Real.sqrt_one,mul_one] at hfinal
  rw [hsplit,hT,zero_sub,abs_neg]
  exact hfinal

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
