module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Slab

/-! The slab principle for combinations of words, item 3 of the survey. The bounds of the
products with the mirror image come from `Bounded`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {κ L C M Λ l : ℝ} {R n : ℕ} {T : List (ℝ × List Atom)}

theorem abs_sum_le {ι : Type*} {T : List ι} {f : ι → ℝ} {K : ℝ} (h : ∀ t ∈ T, |f t| ≤ K) :
    |(T.map f).sum| ≤ T.length * K := by
  induction T with
  | nil => simp
  | cons t T ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons]
    refine (abs_add_le _ _).trans ?_
    have h1 := h t List.mem_cons_self
    have h2 := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    push_cast
    linarith

/-- The sites read by a combination. -/
def places (T : List (ℝ × List Atom)) : Finset Site := reach (T.flatMap Prod.snd)

theorem mem_places {x : Site} : x ∈ places T ↔ ∃ t ∈ T, ∃ d ∈ t.2, x ∈ d.region := by
  rw [places,mem_reach]
  constructor
  · rintro ⟨d,hd,hx⟩
    obtain ⟨t,ht,hd⟩ := List.mem_flatMap.mp hd
    exact ⟨t,ht,d,hd,hx⟩
  · rintro ⟨t,ht,d,hd,hx⟩
    exact ⟨d,List.mem_flatMap.mpr ⟨t,ht,hd⟩,hx⟩

theorem combination_congr {σ τ : SpinConfiguration N} (h : Set.EqOn σ τ (places T)) :
    combination i j ν R T σ = combination i j ν R T τ := by
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  rw [value_congr (σ := σ) (τ := τ) fun d hd x hx => h (mem_places.mpr ⟨t,ht,d,hd,hx⟩)]

/-- A combination of bounded words is held by the bound of longer words. -/
theorem held_combination (hM : 0 ≤ M) (hC : 0 ≤ C) (hl : 0 ≤ l)
    (hb : ∀ W : List Atom, W.length ≤ 4 * n → Spread κ (3 * L + l) C R W → |mean i j ν R W| ≤ M)
    (hn : T.length ≤ n)
    (hT : ∀ t ∈ T, |t.1| ≤ C ∧ t.2.length ≤ n ∧ Spread κ L C R t.2) (hL : 0 ≤ L) :
    Held i j ν κ l C (2 * n) R (places T) (combination i j ν R T) (n * (C * (n * (C * M)))) := by
  intro m k V hk hside hV hS hd
  have hR : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have hn' : (T.length : ℝ) ≤ n := by exact_mod_cast hn
  rw [combination_square i j ν R T (m.mirror k) (continuous_mirror m k) V]
  refine (abs_sum_le (K := C * (n * (C * M))) fun t ht => ?_).trans
    (mul_le_mul_of_nonneg_right hn' (by positivity))
  rw [abs_mul]
  refine mul_le_mul (hT t ht).1 ?_ (abs_nonneg _) hC
  refine (abs_sum_le (K := C * M) fun t' ht' => ?_).trans
    (mul_le_mul_of_nonneg_right hn' (by positivity))
  rw [abs_mul]
  refine mul_le_mul (hT t' ht').1 (hb _ ?_ ?_) (abs_nonneg _) hC
  · have h1 := (hT t ht).2.1
    have h2 := (hT t' ht').2.1
    simp only [List.length_append,mirrored,List.length_map]
    omega
  have h1 := (hT t ht).2.2.mono le_rfl (show L ≤ 3 * L + l by linarith)
  have h2 := (hT t' ht').2.2.reflect (m := m) hk
  have h3 := hS.mono le_rfl (show l ≤ 3 * L + l by linarith)
  have hin {t : ℝ × List Atom} (ht : t ∈ T) {d : Atom} (hd : d ∈ t.2) {x : Site}
      (hx : x ∈ d.region) : x ∈ places T := mem_places.mpr ⟨t,ht,d,hd,hx⟩
  have hfar {x y : Site} (hx : x ∈ places T) (hy : y ∈ places T) :
      κ * R ≤ dist x (m.mirror k y) := by
    rcases hside with hs | hs
    · exact mirror_far (.inl rfl) (by linarith [hs x hx]) (by linarith [hs y hy])
    · exact mirror_far (.inr rfl) (by linarith [hs x hx]) (by linarith [hs y hy])
  have h4 : Spread κ (3 * L + l) C R (mirrored (m.mirror k) t'.2 ++ V) := by
    refine ⟨fun a ha => (List.mem_append.mp ha).elim (h2.bounded a) (h3.bounded a),
      List.pairwise_append.mpr ⟨h2.apart,h3.apart,fun a ha b hb x hx y hy => ?_⟩⟩
    obtain ⟨d,hd',rfl⟩ := List.mem_map.mp ha
    rw [region_flip] at hx
    obtain ⟨x',hx',rfl⟩ := region_push hx
    rw [dist_comm]
    exact (hd b hb y hy x' (hin ht' hd' hx')).2
  refine ⟨fun a ha => (List.mem_append.mp ha).elim (h1.bounded a) (h4.bounded a),
    List.pairwise_append.mpr ⟨h1.apart,h4.apart,fun a ha b hb x hx y hy => ?_⟩⟩
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨d,hd',rfl⟩ := List.mem_map.mp hb
    rw [region_flip] at hy
    obtain ⟨y',hy',rfl⟩ := region_push hy
    exact hfar (hin ht ha hx) (hin ht' hd' hy')
  · rw [dist_comm]
    exact (hd b hb y hy x (hin ht ha hx)).1

theorem slab_word (hb : Bounded i j ν) (hs : Slab i j ν) : SlabWord i j ν := by
  intro n δ κ L C η hκ hδ hη
  rcases lt_or_ge C 0 with hC | hC
  · refine ⟨1,0,one_pos,fun R _ T W a b c k _ _ hT _ _ _ _ _ _ _ => ?_⟩
    cases T with
    | nil => simpa [combination] using hη.le
    | cons t T => exact absurd ((abs_nonneg _).trans (hT t List.mem_cons_self).1) (not_le.mpr hC)
  choose Mb Rb hMb using fun l : ℕ => hb (4 * n) (κ / 8) (3 * L + l) C (by positivity)
  obtain ⟨ζ,Λ,R₀,hζ,h1⟩ := hs n δ κ L C
    (fun l => n * (C * (n * (C * max (Mb l) 0)))) η hκ hδ hη
  refine ⟨ζ,(Finset.range (Λ + 1)).sup Rb + R₀,hζ,
    fun R hR T W a b c k hab hn hT hc hWn hWS hW hk hside hE => ?_⟩
  refine h1 R ((Nat.le_add_left _ _).trans hR) (places T) (combination i j ν R T) W a b c k hab
    (continuous_combination i j ν R T) (fun σ τ h => combination_congr h) hc (fun x hx => ?_)
    hWn hWS hW (fun l hl => ?_) hk ?_ hE
  · obtain ⟨t,ht,d,hd,hx⟩ := mem_places.mp hx
    exact ⟨((hT t ht).2.2.1.bounded d hd).2 x hx,(hT t ht).2.2.2 d hd x hx⟩
  · refine held_combination (le_max_right _ _) hC (Nat.cast_nonneg l) (fun V hV hVS =>
      (hMb l R ?_ V hV hVS).trans (le_max_left _ _)) hn (fun t ht => ⟨(hT t ht).1,(hT t ht).2.1,
        (hT t ht).2.2.1.mono (by linarith) le_rfl⟩) ((abs_nonneg c).trans hc)
    exact ((Finset.le_sup (f := Rb) (Finset.mem_range.mpr (by omega))).trans
      (Nat.le_add_right _ _)).trans hR
  · refine hside.imp (fun h x hx => ?_) fun h x hx => ?_
    · obtain ⟨t,ht,d,hd,hx⟩ := mem_places.mp hx
      exact h t ht d hd x hx
    · obtain ⟨t,ht,d,hd,hx⟩ := mem_places.mp hx
      exact h t ht d hd x hx

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
