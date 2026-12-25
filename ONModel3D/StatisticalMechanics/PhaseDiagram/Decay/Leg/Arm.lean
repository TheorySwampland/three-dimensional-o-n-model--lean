module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Shell

/-! The open chain from the origin to a far annulus, marked near a shorter distance `r`,
twoplane/average.md (5). The recursion only meets three-point functions with near legs
of length at most `6 r`, for which the far average is already known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg

open MeasureTheory
open Growth hiding Exchange
open Duration (Window windowed unit two windowed_unit)
open Threshold (BoundaryState)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le radius_sub)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}

/-- The weight of a site of the far annulus. -/
def share (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (D : ℕ) : ℝ :=
  (343 * (D:ℝ) ^ 3 * axial i j ν (D / 4))⁻¹

/-- The marks at distance comparable with `r`. -/
def ring (r : ℕ) : Finset Site := {q ∈ box (2 * r) | r ≤ 2 * radius q}

theorem mem_ring {r : ℕ} {q : Site} : q ∈ ring r ↔ radius q ≤ 2 * r ∧ r ≤ 2 * radius q := by
  rw [ring,Finset.mem_filter,radius_le]

theorem envelope_near (p : Profile i j ν) (hρ : 0 ≤ ρ) {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hk : b ≤ k * a) (hk₁ : 1 ≤ k) : envelope i j ν ρ a ≤ (k:ℝ) ^ ρ * envelope i j ν ρ b := by
  have hE := (p.envelope_pos (ρ := ρ) hb).le
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk₁
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  rcases le_total a b with hab | hab
  · refine (envelope_scale ha hab).trans (mul_le_mul_of_nonneg_right ?_ hE)
    refine Real.rpow_le_rpow (by positivity) ?_ hρ
    rw [div_le_iff₀ ha']
    exact_mod_cast hk
  · exact (p.envelope_anti hρ hb hab).trans
      (le_mul_of_one_le_left hE (Real.one_le_rpow hk' hρ))

/-- The separated moments of the marks, average.md (5). -/
theorem far_load (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (m : ℕ) :
    ∃ A U : ℝ, 0 < A ∧ 0 < U ∧ ∀ (r s D : ℕ) (Z : ℝ), 64 ≤ r → 256 * r ≤ s → 32 * s ≤ D → 1 ≤ Z →
      (∀ t, 1 ≤ t → t ≤ 6 * r → Far i j ν ρ Z t) →
      Chain.Separated i j ν m ρ (ring r) (2 * r) ({0} ×ˢ annulus D (s - 2 * r))
        (fun _ => share i j ν D) (U * envelope i j ν ρ r) (A * Z) := by
  have p := profile h hij
  obtain ⟨C₁,hC₁,h₁⟩ := triple_pair h hij hρ
  let K := max 1 (max ((4:ℝ) ^ ρ) (C₁ * (24:ℝ) ^ ρ))
  have hK₁ : 1 ≤ K := le_max_left _ _
  have hK₂ : (4:ℝ) ^ ρ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₃ : C₁ * (24:ℝ) ^ ρ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C₂,hC₂,h₂⟩ := table_bound h hij hρ (m + 2) K
  have hb₁ := p.double_pos 1
  let A := max 1 C₂
  let U := max ((16:ℝ) ^ ρ) (1 / double i j ν 1)
  have hU : 0 < U := lt_max_of_lt_left (by positivity)
  refine ⟨A,U,lt_max_of_lt_left one_pos,hU,fun r s D Z hr hs hD hZ hfar => ?_⟩
  have hZ₀ : 0 < Z := one_pos.trans_le hZ
  have hD₁ : 1 ≤ D := by omega
  have hDr : (0:ℝ) < D := by exact_mod_cast hD₁
  have hr₀ : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hgD := p.pos (D / 4)
  let κ := share i j ν D
  have hκ : 0 < κ := by unfold κ share; positivity
  have hκ₁ : κ * (343 * (D:ℝ) ^ 3 * axial i j ν (D / 4)) = 1 := by
    unfold κ share; field_simp
  let T := annulus D (s - 2 * r)
  have hE := p.envelope_pos (ρ := ρ) (by omega : 1 ≤ r)
  -- ordinary labels against the annulus
  have total {z : Site} (hz : radius z ≤ 3 * r) : ∑ t ∈ T, κ * charge i j 1 ν (t - z) ≤ 1 := by
    refine (Finset.sum_le_card_nsmul _ _ (κ * axial i j ν (D / 4)) fun t ht => ?_).trans ?_
    · refine mul_le_mul_of_nonneg_left ((p.axis_le _).trans (p.anti ?_)) hκ.le
      have h₃ := mem_annulus.mp (annulus_shift (t := s - 5 * r) ht (x := z) (by omega))
      omega
    · rw [nsmul_eq_mul]
      calc ((T.card : ℝ)) * (κ * axial i j ν (D / 4))
          ≤ 343 * (D:ℝ) ^ 3 * (κ * axial i j ν (D / 4)) :=
            mul_le_mul_of_nonneg_right (card_annulus hD₁ _) (by positivity)
        _ = κ * (343 * (D:ℝ) ^ 3 * axial i j ν (D / 4)) := by ring
        _ = 1 := hκ₁
  -- double labels against the annulus
  have arm {x z : Site} (hx : radius x ≤ 3 * r) (hz₁ : 1 ≤ radius (z - x))
      (hz₂ : radius (z - x) ≤ 6 * r) :
      ∑ t ∈ T, κ * triple i j ν x z t ≤ Z * envelope i j ν ρ (radius (z - x)) := by
    rw [← Finset.mul_sum]
    have h₃ := (hfar _ hz₁ hz₂).shift h p (x := x) (z := z) (s := s - 2 * r) (D := D) rfl
      (by omega) (by omega)
    have hEt := (p.envelope_pos (ρ := ρ) hz₁).le
    calc _ ≤ κ * (Z * ((D:ℝ) ^ 3 * axial i j ν (D / 4) * envelope i j ν ρ (radius (z - x)))) :=
          mul_le_mul_of_nonneg_left h₃ hκ.le
      _ = κ * (343 * (D:ℝ) ^ 3 * axial i j ν (D / 4)) *
            (Z * envelope i j ν ρ (radius (z - x))) / 343 := by ring
      _ = Z * envelope i j ν ρ (radius (z - x)) / 343 := by rw [hκ₁,one_mul]
      _ ≤ _ := div_le_self (by positivity) (by norm_num)
  refine ⟨by omega,Finset.filter_subset _ _,fun _ => hκ.le,by positivity,by positivity,?_,?_,?_⟩
  · rw [Finset.sum_product,Finset.sum_singleton]
    simpa only [p.one] using total (z := 0) (by simp)
  · refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hZ)
      (one_le_pow₀ ?_)
    have h₃ := Profile.envelope_floor (i := i) (j := j) (ν := ν) (ρ := ρ) (by omega : 1 ≤ r)
    have h₄ : (r:ℝ) ^ ρ ≤ ((2 * r : ℕ) : ℝ) ^ ρ :=
      Real.rpow_le_rpow hr₀.le (by push_cast; linarith) hρ
    calc (1:ℝ) ≤ (r:ℝ) ^ ρ * envelope i j ν ρ r / double i j ν 1 := by rwa [one_le_div hb₁]
      _ = (r:ℝ) ^ ρ * (1 / double i j ν 1 * envelope i j ν ρ r) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · intro l hl hu X Y hXY _ hS hsep
    have hl₀ : (0:ℝ) < l := by exact_mod_cast hl
    let e := min l (r / 8)
    have he₁ : 1 ≤ e := by unfold e; omega
    have he₂ : e ≤ r / 8 := min_le_right _ _
    let G := √(axial i j ν (e / 4))
    have hG₀ : 0 < G := Real.sqrt_pos.mpr (p.pos _)
    have hG₁ : G ≤ 1 := Real.sqrt_le_one.mpr (p.le_one _)
    let φ : Bool → Window := fun a => cond a (unit 0) (uniform T κ)
    let w : Bool → ℝ := fun a => cond a G (Z / G)
    let zone : Set Site := {z | r ≤ 4 * radius z ∧ radius z ≤ 3 * r}
    have hφ : ∀ a, 0 ≤ φ a ∧ φ a ≠ 0 := by
      rintro (_ | _)
      · exact ⟨uniform_nonneg hκ.le,uniform_ne_zero hκ.ne' (annulus_nonempty (by omega))⟩
      · exact ⟨unit_nonneg _,unit_ne_zero _⟩
    have hsmall {z : Site} (hz : z ∈ zone) : √(axial i j ν (radius z)) ≤ G :=
      Real.sqrt_le_sqrt (p.anti (by have := hz.1; omega))
    have hZG : G * (Z / G) = Z := mul_div_cancel₀ _ hG₀.ne'
    have both₀ {x : Site} (hx : x ∈ zone) :
        windowed i j ν {unit x,unit x} {unit 0,uniform T κ} ≤
          K * (envelope i j ν ρ r * (G * (Z / G))) := by
      have hrx : radius (0 - x) = radius x := by rw [zero_sub,radius_neg]
      rw [triple_uniform,hZG]
      refine (arm (x := x) (z := 0) hx.2 (by have := hx.1; omega) (by have := hx.2; omega)).trans ?_
      rw [hrx]
      have h₃ := (envelope_near p hρ (a := radius x) (b := r) (k := 4) (by have := hx.1; omega)
        (by omega) hx.1 (by norm_num)).trans (mul_le_mul_of_nonneg_right hK₂ hE.le)
      calc _ ≤ Z * (K * envelope i j ν ρ r) := mul_le_mul_of_nonneg_left h₃ hZ₀.le
        _ = _ := by ring
    have rd : Reading i j ν ρ K G (envelope i j ν ρ r) zone φ w ∅ Finset.univ := by
      refine ⟨hφ,?_,⟨hG₀.le,hG₁⟩,hE.le,?_,by simp,?_,?_⟩
      · rintro (_ | _)
        exacts [(div_pos hZ₀ hG₀).le,hG₀.le]
      · rintro (_ | _) z hz
        · change two i j ν (unit z) (uniform T κ) ≤ G * (Z / G)
          rw [two_uniform p,hZG]
          exact (total hz.2).trans hZ
        · change two i j ν (unit z) (unit 0) ≤ G * G
          rw [two_unit p,zero_sub,p.even]
          refine (p.axis_le z).trans ?_
          rw [← Real.mul_self_sqrt (p.pos (radius z)).le]
          exact mul_self_le_mul_self (Real.sqrt_nonneg _) (hsmall hz)
      · rintro (_ | _) x hx z hz hne
        · change windowed i j ν {unit x,unit x} {unit z,uniform T κ} ≤ _
          have hzx : 1 ≤ radius (z - x) := by
            by_contra hn
            exact hne (sub_eq_zero.mp (radius_eq_zero.mp (by omega)))
          have hzx' : radius (z - x) ≤ 6 * r := by
            have := radius_triangle z 0 x
            rw [sub_zero,zero_sub,radius_neg] at this
            have := hx.2
            have := hz.2
            omega
          rw [triple_uniform]
          refine (arm hx.2 hzx hzx').trans ?_
          have hEt := (p.envelope_pos (ρ := ρ) hzx).le
          have hmax : Z ≤ max G √(axial i j ν (radius (z - x))) * (Z / G) := by
            calc Z = G * (Z / G) := hZG.symm
              _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (div_pos hZ₀ hG₀).le
          calc Z * envelope i j ν ρ (radius (z - x))
              = envelope i j ν ρ (radius (z - x)) * Z := mul_comm _ _
            _ ≤ envelope i j ν ρ (radius (z - x)) *
                  (max G √(axial i j ν (radius (z - x))) * (Z / G)) :=
                mul_le_mul_of_nonneg_left hmax hEt
            _ ≤ _ := le_mul_of_one_le_left (mul_nonneg hEt (hZ₀.le.trans hmax)) hK₁
        · change windowed i j ν {unit x,unit x} {unit z,unit 0} ≤ _
          have hzx : 1 ≤ radius (z - x) := by
            by_contra hn
            exact hne (sub_eq_zero.mp (radius_eq_zero.mp (by omega)))
          have hzx' : radius (z - x) ≤ 6 * r := by
            have := radius_triangle z 0 x
            rw [sub_zero,zero_sub,radius_neg] at this
            have := hx.2
            have := hz.2
            omega
          have hrx : radius (0 - x) = radius x := by rw [zero_sub,radius_neg]
          have hx₁ : 1 ≤ radius x := by have := hx.1; omega
          rw [triple_unit]
          refine (h₁ x z 0 hzx (by rw [hrx]; exact hx₁)).trans ?_
          rw [hrx]
          have h₃ : envelope i j ν ρ (min (radius (z - x)) (radius x)) ≤
              (24:ℝ) ^ ρ * envelope i j ν ρ (radius (z - x)) := by
            refine envelope_near p hρ (k := 24) (by omega) hzx ?_ (by norm_num)
            have := hx.1
            omega
          have hEt := (p.envelope_pos (ρ := ρ) hzx).le
          change _ ≤ K * (envelope i j ν ρ (radius (z - x)) *
            (max G √(axial i j ν (radius (z - x))) * G))
          calc _ ≤ C₁ * ((24:ℝ) ^ ρ * envelope i j ν ρ (radius (z - x))) *
                (max G √(axial i j ν (radius (z - x))) * G) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left h₃ hC₁.le)
                  (mul_le_mul (le_max_right _ _) (hsmall hx) (Real.sqrt_nonneg _)
                    (hG₀.le.trans (le_max_left _ _))) (by positivity) (by positivity)
            _ = C₁ * (24:ℝ) ^ ρ * (envelope i j ν ρ (radius (z - x)) *
                (max G √(axial i j ν (radius (z - x))) * G)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hK₃ (mul_nonneg hEt
                (mul_nonneg (hG₀.le.trans (le_max_left _ _)) hG₀.le))
      · rintro x hx (_ | _) (_ | _) hne -
        · exact (hne rfl).elim
        · change windowed i j ν {unit x,unit x} {uniform T κ,unit 0} ≤
            K * (envelope i j ν ρ r * (Z / G * G))
          rw [Multiset.pair_comm (uniform T κ),mul_comm (Z / G)]
          exact both₀ hx
        · exact both₀ hx
        · exact (hne rfl).elim
    obtain ⟨pX,pY,pXY⟩ := List.pairwise_append.mp hsep
    let x : Fin X.length ⊕ Fin Y.length → Site := Sum.elim X.get Y.get
    have hmem (k) : x k ∈ ring r := by
      rcases k with k | k
      · exact hS _ (List.mem_append_left _ (List.get_mem _ _))
      · exact hS _ (List.mem_append_right _ (List.get_mem _ _))
    have cast {a b : Site} (h : (l:ℝ) ≤ dist a b) : l ≤ radius (a - b) := by
      rw [← radius_sub] at h; exact_mod_cast h
    have pair {Q : List Site} (hQ : Q.Pairwise fun x y => (l:ℝ) ≤ dist x y)
        (a b : Fin Q.length) (hab : a ≠ b) : l ≤ radius (Q.get a - Q.get b) := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact cast (List.pairwise_iff_get.mp hQ a b h)
      · rw [radius_comm]; exact cast (List.pairwise_iff_get.mp hQ b a h)
    have hx (a b) (hab : a ≠ b) : l ≤ radius (x a - x b) := by
      rcases a with a | a <;> rcases b with b | b
      · exact pair pX a b fun h => hab (by rw [h])
      · exact cast (pXY _ (List.get_mem _ _) _ (List.get_mem _ _))
      · rw [radius_comm]; exact cast (pXY _ (List.get_mem _ _) _ (List.get_mem _ _))
      · exact pair pY a b fun h => hab (by rw [h])
    have hh := h₂ x (fun _ => e) φ w G (envelope i j ν ρ r) zone (Finset.univ.map .inl)
      (Finset.univ.map .inr) ∅ Finset.univ rd (fun _ => he₁) (fun k t ht => by
        obtain ⟨k₁,k₂⟩ := mem_ring.mp (hmem k)
        have h₃ := radius_shift' (x k) 0 t
        have h₄ := radius_add (x k) (axis t)
        rw [sub_zero,sub_zero] at h₃
        rw [radius_axis] at h₄
        exact ⟨by omega,by omega⟩)
      (fun a b hab => le_max_of_le_right ((min_le_left _ _).trans (hx a b hab))) (fun _ => le_rfl)
      (fun _ => p.envelope_anti hρ he₁ (by omega)) (by simp [Finset.disjoint_left]) (by simp)
      (by simp; omega)
    obtain ⟨d₁,d₂⟩ := doubledWindow_list (X := X) (Y := Y) φ
    rw [d₁,d₂] at hh
    have hsum : ∑ p' ∈ ({0} : Finset Site) ×ˢ T, κ *
        table i j ν ↑(X ++ X) ↑(p'.1 :: p'.2 :: (Y ++ Y)) =
        windowed i j ν (((X ++ X : List Site) : Multiset Site).map unit)
          (φ true ::ₘ φ false ::ₘ ((Y ++ Y : List Site) : Multiset Site).map unit) := by
      rw [Finset.sum_product,Finset.sum_singleton,Multiset.cons_swap]
      refine ((windowed_uniform _ (unit 0 ::ₘ _) T κ).trans (Finset.sum_congr rfl fun t _ => ?_)).symm
      rw [Multiset.cons_swap,← windowed_unit]
      rfl
    rw [hsum]
    refine hh.trans ?_
    have hc : (Finset.univ.map .inl ∪ Finset.univ.map .inr :
        Finset (Fin X.length ⊕ Fin Y.length)).card = m := by
      rw [Finset.card_union_of_disjoint (by simp [Finset.disjoint_left])]
      simpa using hXY
    have hw : ∏ a ∈ (∅ ∪ Finset.univ : Finset Bool), w a = Z := by
      rw [Finset.empty_union,Fintype.prod_bool]; exact hZG
    rw [Finset.prod_const,hc,hw]
    have hEe : envelope i j ν ρ e ≤ ((2 * r : ℕ) : ℝ) ^ ρ * (U * envelope i j ν ρ r) *
        (l:ℝ) ^ (-ρ) := by
      have he₀ : (0:ℝ) < e := by exact_mod_cast he₁
      refine (envelope_scale he₁ (by omega : e ≤ r)).trans ?_
      have hq : (r:ℝ) / e ≤ 16 * ((2 * r : ℕ) : ℝ) / l := by
        rw [div_le_div_iff₀ he₀ hl₀]
        have : l ≤ 32 * e := by unfold e; omega
        have := Nat.mul_le_mul_left r this
        calc (r:ℝ) * l ≤ ((r * (32 * e) : ℕ) : ℝ) := by exact_mod_cast this
          _ = _ := by push_cast; ring
      refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hq hρ) hE.le).trans ?_
      rw [Real.div_rpow (by positivity) hl₀.le,Real.mul_rpow (by norm_num) (by positivity),
        Real.rpow_neg hl₀.le]
      calc _ = ((2 * r : ℕ) : ℝ) ^ ρ * ((16:ℝ) ^ ρ * envelope i j ν ρ r) * ((l:ℝ) ^ ρ)⁻¹ := by ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    have hpow := pow_le_pow_left₀ (p.envelope_pos he₁).le hEe m
    calc C₂ * envelope i j ν ρ e ^ m * Z
        ≤ A * (((2 * r : ℕ) : ℝ) ^ ρ * (U * envelope i j ν ρ r) * (l:ℝ) ^ (-ρ)) ^ m * Z := by
          have := (p.envelope_pos (ρ := ρ) he₁).le
          gcongr
          exact le_max_right _ _
      _ = _ := by rw [mul_pow (((2 * r : ℕ) : ℝ) ^ ρ * (U * envelope i j ν ρ r))]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg
end
