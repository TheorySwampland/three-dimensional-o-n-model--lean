module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Volume

/-! The averages of the deficit forms over dyadic scales and their homogeneity,
summable/average.md (4), (5), (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open MeasureTheory Filter
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ : (ℕ → ℝ) →ₗ[ℝ] ℝ} {f g h l : Space → ℝ}

theorem Window.le_cube (hf : Window f) :
    ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C * unitCube n x := by
  obtain ⟨K,C,h⟩ := hf
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt K (one_lt_two (α := ℝ))
  refine ⟨n,max C 0,le_max_right _ _,fun x => ?_⟩
  unfold unitCube
  split_ifs with hx
  · rw [mul_one]
    exact (h x).1.trans (le_max_left _ _)
  · push Not at hx
    obtain ⟨l,hl⟩ := hx
    rw [(h x).2 (hn.trans (hl.trans_le (PiLp.norm_apply_le x l))),abs_zero,mul_zero]

theorem unitCube_mono {m n : ℕ} (h : m ≤ n) (x : Space) : unitCube m x ≤ unitCube n x := by
  unfold unitCube
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (fun l => (h1 l).trans (pow_le_pow_right₀ one_le_two h)) h2
  · exact zero_le_one
  · exact le_rfl

/-- A common box for four windows. -/
theorem exists_common (hf : Window f) (hg : Window g) (hh : Window h) (hl : Window l) :
    ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (∀ x, |f x| ≤ C * unitCube n x) ∧ (∀ x, |g x| ≤ C * unitCube n x) ∧
      (∀ x, |h x| ≤ C * unitCube n x) ∧ ∀ x, |l x| ≤ C * unitCube n x := by
  obtain ⟨n1,C1,h1,l1⟩ := hf.le_cube
  obtain ⟨n2,C2,h2,l2⟩ := hg.le_cube
  obtain ⟨n3,C3,h3,l3⟩ := hh.le_cube
  obtain ⟨n4,C4,h4,l4⟩ := hl.le_cube
  have key {u : Space → ℝ} {m : ℕ} {B : ℝ} (hm : m ≤ n1+n2+n3+n4) (hB : B ≤ C1+C2+C3+C4)
      (hu : ∀ x, |u x| ≤ B * unitCube m x) (x : Space) :
      |u x| ≤ (C1+C2+C3+C4) * unitCube (n1+n2+n3+n4) x :=
    (hu x).trans (mul_le_mul hB (unitCube_mono hm x) (unitCube_nonneg _ _) (by linarith))
  exact ⟨n1+n2+n3+n4,C1+C2+C3+C4,by linarith,key (by omega) (by linarith) l1,
    key (by omega) (by linarith) l2,key (by omega) (by linarith) l3,
    key (by omega) (by linarith) l4⟩

theorem scaled_mild (hs : IsSpinSymmetric ν)
    (hp : ∀ f h k : Site →₀ ℝ, 0 ≤ h → 0 ≤ k → 0 ≤ form i j ν f f h k)
    (hd : Divergent (deficit i j ν)) (hf : Window f) (hg : Window g) (hh : Window h)
    (hl : Window l) : Mild (deficit i j ν) fun k => scaled i j hs k f g h l := by
  obtain ⟨n,C,hC,l1,l2,l3,l4⟩ := exists_common hf hg hh hl
  refine .of_eventually hd (((Mild.self hd).laterN hd n).smul (C*C*C*C*1024^n))
    ((eventually_ge_atTop n).mono fun k hk => ?_)
  refine (scaled_le hs hp hk hC hC hC hC l1 l2 l3 l4).trans ((le_abs_self _).trans_eq ?_)
  rw [Pi.smul_apply,smul_eq_mul,← mul_assoc]

/-- The averaged form. -/
def averaged (i j : Fin N) (hs : IsSpinSymmetric ν) (Λ : (ℕ → ℝ) →ₗ[ℝ] ℝ) : Form :=
  ofFun (fun f g h l => Λ fun k => scaled i j hs k f g h l)
    (fun f g h l => congrArg Λ (funext fun k => by
      rw [scaled_apply,scaled_apply,form_swap hs]))
    (fun f g h l => congrArg Λ (funext fun k => by
      rw [scaled_apply,scaled_apply,form_pair hs]))
    (fun f f' g h l => by
      rw [← map_add]
      exact congrArg Λ (funext fun k => by simp only [map_add,LinearMap.add_apply,Pi.add_apply]))
    (fun c f g h l => by
      rw [← smul_eq_mul,← map_smul]
      exact congrArg Λ (funext fun k => by
        simp only [map_smul,LinearMap.smul_apply,Pi.smul_apply]))

theorem averaged_apply (hs : IsSpinSymmetric ν) (f g h l : Space → ℝ) :
    averaged i j hs Λ f g h l = Λ fun k => scaled i j hs k f g h l := rfl

theorem dyadic_add {k m : ℕ} (hk : m ≤ k) (x : Site) (a : Fin 3 → ℤ) :
    dyadic k x + dyadic m a = dyadic k (x + (2^(k-m) : ℤ) • a) := by
  ext l
  rw [PiLp.add_apply,dyadic_apply,dyadic_apply,dyadic_apply]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  push_cast
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left,pow_add]
  field_simp

theorem Window.translate (hf : Window f) (b : Space) : Window fun x => f (x + b) := by
  obtain ⟨K,C,h⟩ := hf
  refine ⟨K + ‖b‖,C,fun x => ⟨(h _).1,fun hx => (h _).2 ?_⟩⟩
  have := norm_sub_le (x+b) b
  rw [add_sub_cancel_right] at this
  linarith

theorem Window.dilate (hf : Window f) : Window fun x => f ((1/2:ℝ) • x) := by
  obtain ⟨K,C,h⟩ := hf
  refine ⟨2*K,C,fun x => ⟨(h _).1,fun hx => (h _).2 ?_⟩⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  linarith

/-- The laws of the averages. -/
theorem averaged_homogeneous (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν)
    (hp : ∀ f h k : Site →₀ ℝ, 0 ≤ h → 0 ≤ k → 0 ≤ form i j ν f f h k)
    (hd : Divergent (deficit i j ν)) (hΛ : IsAverage (deficit i j ν) Λ) :
    Homogeneous (averaged i j hs Λ) where
  swap f g h l := congrArg Λ (funext fun k => (scaled_positive hs hp k).swap f g h l)
  pair f g h l := congrArg Λ (funext fun k => (scaled_positive hs hp k).pair f g h l)
  nonneg f h l hf hh hl ph pl := hΛ.nonneg _ (scaled_mild hs hp hd hf hf hh hl)
    (.of_forall fun k => (scaled_positive hs hp k).nonneg f h l hf hh hl ph pl)
  bound n f hf hn := by
    have lf (x : Space) : |f x| ≤ 1 * unitCube n x := by
      rw [abs_of_nonneg (hf x).1,one_mul]
      unfold unitCube
      split_ifs with hx
      · exact (hf x).2
      · exact (by_contra fun h0 => hx (hn x h0) : f x = 0).le
    have hw : Window f := (unitCube_window n).dominated fun x => by
      rw [abs_of_nonneg (unitCube_nonneg n x)]
      simpa only [one_mul] using lf x
    have hm := ((Mild.self hd).laterN hd n).smul (1024^n)
    have := hΛ.mono (scaled_mild hs hp hd hw hw hw hw) hm ((eventually_ge_atTop n).mono
      fun k hk => (le_abs_self _).trans ((scaled_le hs hp hk zero_le_one zero_le_one zero_le_one
        zero_le_one lf lf lf lf).trans_eq (by simp)))
    rwa [map_smul,hΛ.shiftN hd (.self hd) n,hΛ.norm,smul_eq_mul,mul_one] at this
  shift m a f g h l hf hg hh hl := by
    refine hΛ.congr ?_
    filter_upwards [eventually_ge_atTop m,(hf.translate (dyadic m a)).eventually_sample,
      (hg.translate (dyadic m a)).eventually_sample,(hh.translate (dyadic m a)).eventually_sample,
      (hl.translate (dyadic m a)).eventually_sample,hf.eventually_sample,hg.eventually_sample,
      hh.eventually_sample,hl.eventually_sample] with k hk f1 g1 h1 l1 f2 g2 h2 l2
    let b : Site := (2^(k-m) : ℤ) • a
    let θ : Site → Site := fun x => -b + x
    have hθ : Function.Injective θ := fun x y h => add_left_cancel h
    have key {u : Space → ℝ} (e1 : ∀ x, sample k (fun x => u (x + dyadic m a)) x =
        u (dyadic k x + dyadic m a)) (e2 : ∀ x, sample k u x = u (dyadic k x)) :
        sample k (fun x => u (x + dyadic m a)) = (sample k u).mapDomain θ := by
      ext x
      have hx : x = θ (x + b) := by simp only [θ]; abel
      rw [e1,dyadic_add hk,← e2]
      conv_rhs => rw [hx,Finsupp.mapDomain_apply_of_injective hθ]
    rw [scaled_apply,scaled_apply,key f1 f2,key g1 g2,key h1 h2,key l1 l2]
    congr 1
    exact form_map (ht (-b)) _ _ _ _
  scale f g h l hf hg hh hl := by
    have key {u : Space → ℝ} (hu : Window u) : ∀ᶠ k in atTop,
        sample k (fun x => u ((1/2:ℝ) • x)) = sample (k+1) u := by
      filter_upwards [hu.dilate.eventually_sample,(tendsto_add_atTop_nat 1).eventually
        hu.eventually_sample] with k h1 h2
      ext x
      rw [h1,h2]
      congr 1
      ext l
      rw [PiLp.smul_apply,dyadic_apply,dyadic_apply,smul_eq_mul,pow_succ]
      field_simp
    rw [averaged_apply,averaged_apply,← hΛ.shift _ (scaled_mild hs hp hd hf hg hh hl),
      ← smul_eq_mul,← map_smul]
    refine hΛ.congr ?_
    filter_upwards [key hf,key hg,key hh,key hl] with k e1 e2 e3 e4
    rw [Pi.smul_apply,scaled_apply,scaled_apply,e1,e2,e3,e4,smul_eq_mul,pow_succ]
    field_simp

/-- The normalization (5). -/
theorem averaged_unitCube (hs : IsSpinSymmetric ν) (hΛ : IsAverage (deficit i j ν) Λ) :
    averaged i j hs Λ (unitCube 0) (unitCube 0) (unitCube 0) (unitCube 0) = 1 := by
  rw [averaged_apply,← hΛ.norm]
  exact congrArg Λ (funext fun k => by
    rw [scaled_unitCube hs (Nat.zero_le k),pow_zero,one_mul,add_zero])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
