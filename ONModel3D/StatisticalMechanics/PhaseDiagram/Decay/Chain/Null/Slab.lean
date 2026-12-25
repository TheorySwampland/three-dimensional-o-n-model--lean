module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Far
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Place
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Split

/-! The slab principle for words of labels, item 3 of the survey: the reflected squares are
bounded by `Held` and `Bounded`, and a word is split into the parts on the two sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {κ L C M Λ l : ℝ} {R n : ℕ} {A : Finset Site} {O : SpinConfiguration N → ℂ} {W : List Atom}

/-- The sites read by a word. -/
def reach (W : List Atom) : Finset Site := W.foldr (fun d s => d.region ∪ s) ∅

theorem mem_reach {x : Site} : x ∈ reach W ↔ ∃ d ∈ W, x ∈ d.region := by
  induction W with
  | nil => simp [reach]
  | cons d W ih =>
    have h : reach (d :: W) = d.region ∪ reach W := rfl
    rw [h,Finset.mem_union,ih]
    simp

theorem moved_value (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (W : List Atom) (v : Site) :
    moved (value i j ν R W) v = value i j ν R (W.map (Atom.push (v + ·))) := by
  funext σ
  exact (value_push i j ν R (v + ·) W σ).symm

theorem push_all {P : Site → Prop} {v : Site} (h : ∀ x ∈ reach W, P (v + x)) :
    ∀ d ∈ W.map (Atom.push (v + ·)), ∀ x ∈ d.region, P x := by
  intro d hd x hx
  obtain ⟨d',hd',rfl⟩ := List.mem_map.mp hd
  obtain ⟨y,hy,rfl⟩ := region_push hx
  exact h y (mem_reach.mpr ⟨d',hd',hy⟩)

/-- The bounds of the reflected squares used by the slab principle. -/
theorem checked_word (hO : Continuous O) (hH : Held i j ν κ Λ C (2 * n) R A O M)
    (h1 : Held i j ν κ Λ C (2 * n) R ∅ (fun _ => 1) M) {U : Bool → List Atom}
    (hn : (U false ++ U true).length ≤ n) (hS : Spread κ L C R (U false ++ U true)) (hL : 0 ≤ L)
    (hl : 0 ≤ l) (hΛ : 3 * (L + l) + l ≤ Λ) :
    Checked ν κ l R A O (fun t => reach (U t)) (fun t => value i j ν R (U t)) M := by
  have hR : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have hn' (t : Bool) : (U t).length ≤ n := by
    rw [List.length_append] at hn
    cases t <;> omega
  have hS' (t : Bool) : Spread κ L C R (U t) := by
    cases t
    · exact hS.left
    · exact hS.right
  have hm (t : Bool) (v : Site) (hv : ‖v‖ ≤ l * R) :
      Spread κ (L + l) C R ((U t).map (Atom.push (v + ·))) :=
    (hS' t).move fun d hd x hx => (norm_add_le v x).trans (by
      have := ((hS' t).bounded d hd).2 x hx
      linarith)
  have hw (F : SpinConfiguration N → ℂ) : (fun σ => (1:ℂ) * F σ) = F := funext fun σ => one_mul _
  refine ⟨fun m k t v e he hk hv hA hB hd => ?_,fun m k t v e he hk hv hB => ?_,
    fun m k u v e he hk hu hv hB hB' hd => ?_⟩
  · rw [moved_value]
    exact echo_le hH (by simpa using hn' t) (hm t v hv) hk hΛ (by positivity) hl he hA
      (push_all hB) (push_all (P := fun x => ∀ y ∈ A, κ * R ≤ dist x y) hd) hO
  · have h2 := echo_le (V := (U t).map (Atom.push (v + ·))) (m := m) h1 (by simpa using hn' t)
      (hm t v hv) hk hΛ (by positivity) hl he (by simp) (push_all hB) (by simp) continuous_const
    rwa [hw,← moved_value] at h2
  · have h3 : Spread κ (L + l) C R
        ((U false).map (Atom.push (u + ·)) ++ (U true).map (Atom.push (v + ·))) := by
      refine ⟨fun a ha => (List.mem_append.mp ha).elim ((hm false u hu).bounded a)
        ((hm true v hv).bounded a),List.pairwise_append.mpr ⟨(hm false u hu).apart,
          (hm true v hv).apart,fun a ha b hb x hx y hy => ?_⟩⟩
      exact push_all (P := fun x => ∀ y ∈ reach (U true), κ * R ≤ dist x (v + y)) hd a ha x hx
        |> fun h => push_all (P := fun y => κ * R ≤ dist x y) h b hb y hy
    have h2 := echo_le (V := (U false).map (Atom.push (u + ·)) ++ (U true).map (Atom.push (v + ·)))
      (m := m) h1 (by simpa using hn) h3 hk hΛ (by positivity) hl he (by simp)
      (fun d hd => (List.mem_append.mp hd).elim (push_all hB d) (push_all hB' d)) (by simp)
      continuous_const
    simp only [moved_value,← value_append]
    rwa [hw] at h2

theorem slab (h : Threshold.BoundaryState β ν) (hb : Bounded i j ν) : Slab i j ν := by
  intro n δ κ L C M η hκ hδ hη
  let Λ' (l : ℕ) : ℕ := ⌈3 * L⌉₊ + 4 * l
  choose Mb Rb hMb using fun l : ℕ => hb (2 * n) (κ / 8) (Λ' l) C (by positivity)
  let M' (l : ℕ) : ℝ := max (M (Λ' l)) (max (Mb l) 0)
  obtain ⟨ζ,Λ,hζ,h1⟩ := slab_core (N := N) (ν := ν) (L := L) (Growth.reflected h).1 hκ hδ (M := M')
    (fun l => (le_max_right _ _).trans (le_max_right _ _)) (by positivity : 0 < η / 2 ^ n)
  obtain ⟨R₁,hR₁⟩ := exists_nat_ge (16 / κ)
  refine ⟨ζ,Λ' Λ,(Finset.range (Λ + 1)).sup Rb + R₁,hζ,
    fun R hR A O W a b c k hab hO hOl hc hA hn hS hW hH hk hside hE => ?_⟩
  have hL : 0 ≤ L := (abs_nonneg c).trans hc
  have hsz : 16 ≤ κ * R := by
    rw [div_le_iff₀ hκ] at hR₁
    have : (R₁:ℝ) ≤ R := by exact_mod_cast (Nat.le_add_left _ _).trans hR
    nlinarith
  have hR0 : (0:ℝ) ≤ R := Nat.cast_nonneg R
  let p : Site → Prop := fun x => (x a : ℝ) ≤ c * R
  have h2 := split_bound (i := i) (j := j) (ν := ν) (κ := κ) (L := L) (C := C) (R := R) (W := W)
    (F := O) (η := η / 2 ^ n) hO p n (by positivity) (fun V hVn hVS hVp hVW => ?_) hn hS
  · refine h2.trans ?_
    calc (2:ℝ) ^ W.length * (η / 2 ^ n) ≤ 2 ^ n * (η / 2 ^ n) := by
          gcongr
          exact one_le_two
      _ = η := by field_simp
  classical
  let q : Atom → Bool := fun d => decide (∀ x ∈ d.region, p x)
  let U : Bool → List Atom := fun t => if t then V.filter (fun d => !q d) else V.filter q
  have hU : (U false ++ U true).Perm V := List.filter_append_perm q V
  have hUS := (hVS.perm hU.symm).mono (show κ / 8 ≤ κ by linarith) le_rfl
  have hUn : (U false ++ U true).length ≤ n := hU.length_eq.trans_le hVn
  have hbox (t : Bool) (x : Site) (hx : x ∈ reach (U t)) :
      ‖x‖ ≤ L * R ∧ 2 * δ * R ≤ sgn t * (x a - c * R) := by
    obtain ⟨d,hd,hxd⟩ := mem_reach.mp hx
    have hdV : d ∈ V := hU.mem_iff.mp (by
      cases t
      · exact List.mem_append_left _ hd
      · exact List.mem_append_right _ hd)
    refine ⟨(hVS.bounded d hdV).2 x hxd,?_⟩
    obtain ⟨d',hd',hs⟩ := hVW d hdV
    have h3 := hW d' hd' x (hs hxd)
    cases t with
    | false =>
      have h4 : p x := of_decide_eq_true (List.mem_filter.mp hd).2 x hxd
      rw [abs_of_nonpos (by linarith [show (x a : ℝ) ≤ c * R from h4])] at h3
      simp only [sgn,Bool.false_eq_true,ite_false,Int.cast_neg,Int.cast_one]
      linarith
    | true =>
      have h4 : ¬ ∀ x ∈ d.region, p x := by simpa [q] using (List.mem_filter.mp hd).2
      have h5 : ¬ p x := (hVp d hdV).resolve_left h4 x hxd
      rw [abs_of_nonneg (by linarith [not_le.mp (show ¬ (x a : ℝ) ≤ c * R from h5)])] at h3
      simpa [sgn] using h3
  have hT (l : ℕ) (hl : l ≤ Λ) :
      Checked ν (κ / 8) l R A O (fun t => reach (U t)) (fun t => value i j ν R (U t)) (M' l) := by
    refine checked_word (Λ := (Λ' l : ℕ)) hO ?_ ?_ hUn hUS hL (Nat.cast_nonneg l) ?_
    · exact fun m k V h1 h2 h3 h4 h5 => (hH (Λ' l) (by simp only [Λ']; omega) m k V h1 h2 h3 h4
        h5).trans (le_max_left _ _)
    · refine held_one fun V hV hVS => (hMb l R ?_ V hV hVS).trans
        ((le_max_left _ _).trans (le_max_right _ _))
      exact ((Finset.le_sup (f := Rb) (Finset.mem_range.mpr (by omega))).trans
        (Nat.le_add_right _ _)).trans hR
    · have := Nat.le_ceil (3 * L)
      simp only [Λ']
      push_cast
      linarith
  have hscene (s : ℤ) (hs : s = 1 ∨ s = -1) : Scene κ δ L c R ⌊κ * R / 8⌋₊ A O
      (fun t => reach (U t)) (fun t => value i j ν R (U t)) a b s :=
    { ne := hab
      sign := hs
      pos := hκ
      le := hδ
      center := hc
      size := hsz
      lower := by
        have := Nat.lt_floor_add_one (κ * R / 8)
        linarith
      upper := Nat.floor_le (by positivity)
      smooth := hO
      local_ := hOl
      smooth' := fun t => continuous_value i j ν R (U t)
      local' := fun t σ τ h => value_congr fun d hd x hx => h (mem_reach.mpr ⟨d,hd,hx⟩)
      inside := hA
      outside := hbox }
  have h6 : against i j ν R O V =
      (∫ σ, O σ * value i j ν R (U false) σ * value i j ν R (U true) σ ∂ν.toMeasure).re := by
    rw [← against_perm hU]
    simp only [against,value_append,mul_assoc]
  rw [h6]
  rcases hside with hs | hs
  · exact h1 c R _ A O _ _ a b 1 k (hscene 1 (.inl rfl)) hT hk
      (fun x hx => by simpa using hs x hx) hE
  · exact h1 c R _ A O _ _ a b (-1) k (hscene (-1) (.inr rfl)) hT hk
      (fun x hx => by simpa using hs x hx) hE

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
