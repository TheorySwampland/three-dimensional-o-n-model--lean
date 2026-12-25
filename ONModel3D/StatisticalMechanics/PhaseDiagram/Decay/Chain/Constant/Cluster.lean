module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Distant
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Place

/-! An observable at a small scale is uncorrelated with a word at a fixed distance, uniformly
in its scale: the slab principle, the bounds of the reflected squares which do not depend
on the scale, and the distant estimate, item 7 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped ComplexConjugate Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The centered value as a combination of words. -/
def centered (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (W : List Atom) :
    List (ℝ × List Atom) := [(1,W),(-mean i j ν R W,[])]

theorem centered_value (R : ℕ) (W : List Atom) (σ : SpinConfiguration N) :
    combination i j ν R (centered i j ν R W) σ = value i j ν R W σ - (mean i j ν R W : ℂ) := by
  simp [combination,centered,value,sub_eq_add_neg]

/-- The reflected squares of a centered shape with a further word are bounded by its size. -/
theorem held_shape (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hn : Null i j ν) (hp : Positive i j ν) (n q : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (D P : ℝ) (hP : 0 ≤ P) : ∃ M : ℝ, ∀ (κ : Fin n → Bool) (w : Fin n → ℝ) (τ L : ℝ), 0 < τ →
      τ ≤ δ → (∀ k, 0 ≤ w k) → Shape.price κ w τ ≤ P → ∀ᶠ R : ℕ in atTop, ∀ (a : Fin n → Atom)
        (A : Finset Site), Shape κ w τ R a → (∀ k, (a k).region ⊆ A) →
          Held i j ν δ L D q R A (combination i j ν R (centered i j ν R (List.ofFn a))) M := by
  obtain ⟨C₂,hC₂,h2⟩ := sharp_append h hij hf hr hn hp (n + n) q hδ D
  obtain ⟨C₁,hC₁,h1⟩ := sharp_append h hij hf hr hn hp n q hδ D
  obtain ⟨C₀,hC₀,h0⟩ := sharp_append h hij hf hr hn hp 0 q hδ D
  refine ⟨C₂ * (P * P) + 2 * ((C₁ * P) * (C₁ * P)) + (C₁ * P) * (C₁ * P) * C₀,
    fun κ w τ L hτ hτδ hw hPw => ?_⟩
  filter_upwards [h2 (Fin.append κ κ) (Fin.append w w) τ L hτ (append_nonneg hw hw),
    h1 κ w τ L hτ hw,h0 Fin.elim0 Fin.elim0 τ L hτ fun k => k.elim0]
    with R g2 g1 g0 a A ha hA m k V hk hside hV hS hd
  have hp0 := Shape.price_nonneg (κ := κ) hτ hw
  have hτR : τ * R ≤ δ * R := by gcongr
  have ha' := (ha.push (m.mirror_isometry k)).flip
  have hfar : ∀ x ∈ A, ∀ y ∈ A, δ * R ≤ dist x (m.mirror k y) := by
    intro x hx y hy
    rcases hside with hs | hs
    · exact mirror_far (e := 1) (.inl rfl) (by simpa using hs x hx) (by simpa using hs y hy)
    · refine mirror_far (e := -1) (.inr rfl) ?_ ?_
      · have := hs x hx
        linarith
      · have := hs y hy
        linarith
  have b2 : |mean i j ν R (List.ofFn a ++ (mirrored (m.mirror k) (List.ofFn a) ++ V))| ≤
      C₂ * (P * P) := by
    have g3 := g2 (Fin.append a fun l => ((a l).push (m.mirror k)).flip) V
      (ha.append ha' fun l l' x hx y hy => by
        obtain ⟨z,hz,rfl⟩ := region_mirrored hy
        exact hτR.trans (hfar x (hA l hx) z (hA l' hz))) hV hS (by
        intro l
        refine Fin.addCases (fun l => ?_) (fun l => ?_) l
        · simp only [Fin.append_left]
          intro x hx b hb y hy
          have g4 := (hd b hb y hy x (hA l hx)).1
          rw [dist_comm] at g4
          exact ⟨hτR.trans g4,g4⟩
        · simp only [Fin.append_right]
          intro x hx b hb y hy
          obtain ⟨z,hz,rfl⟩ := region_mirrored hx
          have g4 := (hd b hb y hy z (hA l hz)).2
          rw [dist_comm] at g4
          exact ⟨hτR.trans g4,g4⟩)
    rw [List.ofFn_fin_append,Shape.price_append,List.append_assoc] at g3
    rw [mirrored_ofFn]
    refine g3.trans ?_
    gcongr
  have b1 : |mean i j ν R (List.ofFn a ++ V)| ≤ C₁ * P := by
    refine (g1 a V ha hV hS fun l x hx b hb y hy => ?_).trans (by gcongr)
    have g4 := (hd b hb y hy x (hA l hx)).1
    rw [dist_comm] at g4
    exact ⟨hτR.trans g4,g4⟩
  have b1' : |mean i j ν R (mirrored (m.mirror k) (List.ofFn a) ++ V)| ≤ C₁ * P := by
    rw [mirrored_ofFn]
    refine (g1 _ V ha' hV hS fun l x hx b hb y hy => ?_).trans (by gcongr)
    obtain ⟨z,hz,rfl⟩ := region_mirrored hx
    have g4 := (hd b hb y hy z (hA l hz)).2
    rw [dist_comm] at g4
    exact ⟨hτR.trans g4,g4⟩
  have b0 : |mean i j ν R V| ≤ C₀ := by
    have g3 := g0 Fin.elim0 V ⟨fun k => k.elim0,fun k => k.elim0,fun k => k.elim0⟩ hV hS
      fun k => k.elim0
    simpa [Shape.price] using g3
  have bm : |mean i j ν R (List.ofFn a)| ≤ C₁ * P := by
    have g3 := g1 a [] ha (Nat.zero_le _) ⟨by simp,List.Pairwise.nil⟩ (by simp)
    rw [List.append_nil] at g3
    exact g3.trans (by gcongr)
  rw [combination_square i j ν R _ _ (continuous_mirror m k)]
  simp only [centered,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,one_mul]
  have g5 : mirrored (m.mirror k) [] = [] := rfl
  simp only [g5,List.nil_append]
  set e := mean i j ν R (List.ofFn a)
  have hC₁P : 0 ≤ C₁ * P := by positivity
  have t1 := mul_le_mul bm b1 (abs_nonneg _) hC₁P
  have t2 := mul_le_mul bm b1' (abs_nonneg _) hC₁P
  have t3 := mul_le_mul (mul_le_mul bm bm (abs_nonneg _) hC₁P) b0 (abs_nonneg _) (by positivity)
  rw [← abs_mul] at t1 t2
  rw [← abs_mul,← abs_mul] at t3
  rw [abs_le] at b2 t1 t2 t3 ⊢
  constructor <;> linarith [b2.1,b2.2,t1.1,t1.2,t2.1,t2.2,t3.1,t3.2]

/-- The factorization of the mean of a word with a shape at a small scale. -/
theorem cluster (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hn : Null i j ν) (hp : Positive i j ν) (hs : Slab i j ν) (n : ℕ)
    {W : List Piece} {p : Space} {r : ℝ} (hr0 : 0 < r) (hW : Clear W) (hW' : Free p r W) {P η : ℝ}
    (hP : 0 ≤ P) (hη : 0 < η) : ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ (ω τ : ℝ) (κ : Fin n → Bool) (w : Fin n → ℝ),
      0 < τ → τ ≤ ω → ω ≤ ω₀ → (∀ k, 0 ≤ w k) → Shape.price κ w τ ≤ P → ∀ᶠ R : ℕ in atTop,
        ∀ a : Fin n → Atom, Shape κ w τ R a →
          (∀ k, ∀ y ∈ (a k).region, dist y (corner R p) ≤ ω * R) →
            |mean i j ν R (List.ofFn a ++ W.map (Piece.atom R)) -
              mean i j ν R (List.ofFn a) * mean i j ν R (W.map (Piece.atom R))| ≤ η := by
  classical
  obtain ⟨m,c,hc,hpc,a₁,ha₁⟩ := hW'
  obtain ⟨b,hb⟩ : ∃ b : Fin 3, a₁ ≠ b := by
    by_cases h0 : a₁ = 0
    · exact ⟨1,by rw [h0]; decide⟩
    · exact ⟨0,h0⟩
  obtain ⟨δ,L,D,hδ,h1⟩ := hW.spread
  set κ₀ := min δ r
  have hκ₀ : 0 < κ₀ := lt_min hδ hr0
  set Λ := max L (‖p‖ + r)
  have hpΛ : ‖p‖ + r ≤ Λ := le_max_right _ _
  obtain ⟨M,hM⟩ := held_shape h hij hf hr hn hp n (2 * W.length) (by positivity : 0 < κ₀ / 8) D P hP
  obtain ⟨ζ,l₀,R₀,hζ,h2⟩ := hs W.length r κ₀ Λ D (fun _ => M) η hκ₀ (min_le_right _ _) hη
  obtain ⟨C,hC,h3⟩ := distant h hij hf hr hn hp n
  refine ⟨min (κ₀ / 8) (min (r / 8) (ζ * r / (C * P ^ 2 + 1))),by positivity,
    fun ω τ κ w hτ hτω hω hw hPw => ?_⟩
  have hω0 : 0 < ω := hτ.trans_le hτω
  have hω1 : ω ≤ κ₀ / 8 := hω.trans (min_le_left _ _)
  have hω2 : ω ≤ r / 8 := hω.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hω3 : ω ≤ ζ * r / (C * P ^ 2 + 1) := hω.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hp0 := Shape.price_nonneg (κ := κ) hτ hw
  have hheld : ∀ᶠ R : ℕ in atTop, ∀ l ∈ Finset.range (l₀ + 1), ∀ (a : Fin n → Atom)
      (A : Finset Site), Shape κ w τ R a → (∀ k, (a k).region ⊆ A) → Held i j ν (κ₀ / 8) (l:ℝ) D
        (2 * W.length) R A (combination i j ν R (centered i j ν R (List.ofFn a))) M :=
    (Finset.range (l₀ + 1)).eventually_all.mpr fun l _ => hM κ w τ l hτ (hτω.trans hω1) hw hPw
  filter_upwards [hheld,h1,h3 κ w τ ω r hτ hw hτω (by linarith),eventually_ge_atTop R₀,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 / r)] with R g1 g2 g3 hR hR2 a ha hx
  have hR0 : (0:ℝ) < R := (by positivity : 0 < 4 / r).trans_le hR2
  have hR1 : 0 < R := by exact_mod_cast hR0
  rw [div_le_iff₀ hr0] at hR2
  have hcorner (e : Fin 3) : (corner R p e : ℝ) ≤ p e * R ∧ p e * R < corner R p e + 1 := by
    rw [mul_comm (p e)]
    exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  have hpe (e : Fin 3) : |p e * R| ≤ ‖p‖ * R := by
    rw [abs_mul,Nat.abs_cast]
    gcongr
    exact Tensor.abs_apply_le p e
  let A : Finset Site := Finset.univ.biUnion fun k => (a k).region
  have hA : ∀ k, (a k).region ⊆ A := fun k => Finset.subset_biUnion_of_mem (fun k => (a k).region)
    (Finset.mem_univ k)
  have hωR : ω * R ≤ r * R / 8 := by
    rw [mul_div_right_comm]
    gcongr
  have hAx : ∀ x ∈ A, ∀ e : Fin 3, |(x e : ℝ) - corner R p e| ≤ ω * R := by
    intro x hxA e
    obtain ⟨k,-,hk⟩ := Finset.mem_biUnion.mp hxA
    refine le_trans ?_ (hx k x hk)
    rw [dist_eq_norm]
    have h5 := norm_le_pi_norm (x - corner R p) e
    rw [Int.norm_eq_abs] at h5
    simpa using h5
  let u : ℤ := ⌈(2 * p b + r) * R⌉
  have hu1 : (2 * p b + r) * R ≤ u := Int.le_ceil _
  have hu2 : (u:ℝ) < (2 * p b + r) * R + 1 := Int.ceil_lt_add_one _
  have key := h2 R hR A (combination i j ν R (centered i j ν R (List.ofFn a)))
    (W.map (Piece.atom R)) a₁ b (p a₁) u hb (continuous_combination i j ν R _)
    (fun σ σ' he => by
      rw [centered_value,centered_value]
      congr 1
      refine value_congr fun d hd y hy => he ?_
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hd
      exact hA k hy)
    ((Tensor.abs_apply_le p a₁).trans ((le_add_of_nonneg_right hr0.le).trans hpΛ))
    (fun x hxA => by
      refine ⟨(pi_norm_le_iff_of_nonneg (by
        exact mul_nonneg ((by positivity : 0 ≤ ‖p‖ + r).trans hpΛ) hR0.le)).mpr fun e => ?_,?_⟩
      · rw [Int.norm_eq_abs]
        have h5 := abs_le.mp (hAx x hxA e)
        have h6 := abs_le.mp (hpe e)
        have h7 := hcorner e
        have h8 : (‖p‖ + r) * R ≤ Λ * R := by gcongr
        rw [abs_le]
        constructor <;> nlinarith [h5.1,h5.2,h6.1,h6.2,h7.1,h7.2]
      · have h5 := abs_le.mp (hAx x hxA a₁)
        have h7 := hcorner a₁
        rw [abs_le]
        constructor <;> nlinarith [h5.1,h5.2,h7.1,h7.2])
    (List.length_map _).le (g2.mono (min_le_left _ _) (le_max_left _ _))
    (fun d hd x hxd => by
      obtain ⟨d,hdW,rfl⟩ := List.mem_map.mp hd
      obtain ⟨q,hq,h5⟩ := region_near hR1 hxd
      obtain ⟨k,hk⟩ := hc.inside d hdW
      have h6 := hk hq
      rw [Metric.mem_closedBall,dist_eq_norm] at h6
      have h7 := (Tensor.abs_apply_le (q - c k) a₁).trans h6
      have h8 := (Tensor.abs_apply_le (point R x - q) a₁).trans h5
      have h9 : (q - c k) a₁ = q a₁ - c k a₁ := rfl
      have h10 : (point R x - q) a₁ = (x a₁ : ℝ) / R - q a₁ := rfl
      rw [h9] at h7
      rw [h10] at h8
      have h11 := ha₁ k
      have h12 : (2:ℝ) / R ≤ r := by
        rw [div_le_iff₀ hR0]
        linarith
      have h13 : 2 * r ≤ |(x a₁ : ℝ) / R - p a₁| := by
        have h14 := abs_sub_le (p a₁) ((x a₁ : ℝ) / R) (c k a₁)
        have h15 := abs_sub_le ((x a₁ : ℝ) / R) (q a₁) (c k a₁)
        rw [abs_sub_comm (p a₁) ((x a₁ : ℝ) / R)] at h14
        linarith
      have h16 : (x a₁ : ℝ) - p a₁ * R = ((x a₁ : ℝ) / R - p a₁) * R := by field_simp
      rw [h16,abs_mul,Nat.abs_cast]
      gcongr)
    (fun l hl => g1 l (Finset.mem_range.mpr (by omega)) a A ha hA)
    (by
      have h6 := abs_le.mp (hpe b)
      have h8 : (‖p‖ + r) * R ≤ Λ * R := by gcongr
      rw [abs_le]
      constructor <;> nlinarith [h6.1,h6.2])
    (.inl fun x hxA => by
      have h5 := (abs_le.mp (hAx x hxA b)).2
      have h7 := (hcorner b).1
      have h8 : (2 * x b : ℝ) ≤ u := by nlinarith
      exact_mod_cast h8)
    (by
      have h5 := g3 a (corner R p) b u ha hx (by
        refine le_trans ?_ (le_abs_self _)
        have h7 := (hcorner b).1
        nlinarith)
      have h6 : combination i j ν R (centered i j ν R (List.ofFn a)) = fun σ =>
          value i j ν R (List.ofFn a) σ - (mean i j ν R (List.ofFn a) : ℂ) :=
        funext fun σ => centered_value R _ σ
      rw [h6]
      refine h5.trans ?_
      have h7 : Shape.price κ w τ ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hp0 hPw 2
      calc C * Shape.price κ w τ ^ 2 * (ω / r) ≤ (C * P ^ 2 + 1) * (ω / r) := by
            gcongr
            nlinarith
        _ ≤ ζ := by
            rw [le_div_iff₀ (by positivity)] at hω3
            rw [← mul_div_assoc,div_le_iff₀ hr0]
            linarith)
  have g4 : (∫ σ, combination i j ν R (centered i j ν R (List.ofFn a)) σ *
      value i j ν R (W.map (Piece.atom R)) σ ∂ν.toMeasure).re =
        mean i j ν R (List.ofFn a ++ W.map (Piece.atom R)) -
          mean i j ν R (List.ofFn a) * mean i j ν R (W.map (Piece.atom R)) := by
    have h5 (V : List Atom) : (∫ σ, value i j ν R V σ * value i j ν R (W.map (Piece.atom R)) σ
        ∂ν.toMeasure).re = mean i j ν R (V ++ W.map (Piece.atom R)) := by
      simp only [mean,value_append]
    rw [combination_mean i j ν R _ (continuous_value i j ν R _)]
    simp only [centered,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,one_mul,h5,
      List.nil_append]
    ring
  rwa [g4] at key

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
