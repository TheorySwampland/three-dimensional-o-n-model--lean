module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Reflect
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Step

/-! Positions of words next to a plane: a word and its mirror image are separated, and the
reflected square of an observable times a word is bounded by `Held`, item 3 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {R n : ℕ}
  {κ κ' L Λ C M : ℝ} {V W : List Atom} {m : Normal} {k : ℤ} {e : ℝ} {A : Finset Site}
  {O : SpinConfiguration N → ℂ}

theorem Spread.move (h : Spread κ L C R W) {a : Site}
    (ha : ∀ d ∈ W, ∀ x ∈ d.region, ‖a + x‖ ≤ Λ * R) :
    Spread κ Λ C R (W.map (Atom.push (a + ·))) := by
  refine ⟨fun b hb => ?_,List.pairwise_map.mpr (h.apart.imp fun {b d} hbd x hx y hy => ?_)⟩
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
    refine ⟨(weight_push _ d).trans (h.bounded d hd).1,fun x hx => ?_⟩
    obtain ⟨y,hy,rfl⟩ := region_push hx
    exact ha d hd y hy
  · obtain ⟨x',hx',rfl⟩ := region_push hx
    obtain ⟨y',hy',rfl⟩ := region_push hy
    simpa only [dist_add_left] using hbd x' hx' y' hy'

theorem Spread.mono (h : Spread κ L C R W) (hκ : κ' ≤ κ) (hL : L ≤ Λ) : Spread κ' Λ C R W := by
  have hR : (0:ℝ) ≤ R := Nat.cast_nonneg R
  exact ⟨fun a ha => ⟨(h.bounded a ha).1,fun x hx => ((h.bounded a ha).2 x hx).trans
      (mul_le_mul_of_nonneg_right hL hR)⟩,
    h.apart.imp fun h1 x hx y hy => (mul_le_mul_of_nonneg_right hκ hR).trans (h1 x hx y hy)⟩

/-- Points on the same side of the plane are far from the mirror images of each other. -/
theorem mirror_far (he : e = 1 ∨ e = -1) {x y : Site} {r : ℝ} (hx : e * m.ht x + r ≤ e * k)
    (hy : e * m.ht y + r ≤ e * k) : r ≤ dist x (m.mirror k y) := by
  have h := m.ht_bound x (m.mirror k y)
  rw [m.ht_mirror] at h
  push_cast at h
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  rcases he with rfl | rfl <;> linarith

theorem norm_mirror_le (m : Normal) (k : ℤ) (x : Site) :
    ‖m.mirror k x‖ ≤ 3 * ‖x‖ + |(k:ℝ)| := by
  have h1 := m.dist_mirror k x
  have h2 := m.ht_bound x 0
  rw [map_zero,Int.cast_zero,sub_zero,dist_zero_right] at h2
  have h3 : ‖m.mirror k x‖ ≤ ‖x‖ + dist x (m.mirror k x) := by
    have := norm_le_norm_add_norm_sub' (m.mirror k x) x
    rwa [← dist_eq_norm,dist_comm] at this
  have h4 := abs_sub (k:ℝ) (m.ht x)
  linarith

theorem Spread.reflect (h : Spread κ L C R W) (hk : |(k:ℝ)| ≤ Λ * R) :
    Spread κ (3 * L + Λ) C R (mirrored (m.mirror k) W) := by
  refine ⟨fun b hb => ?_,List.pairwise_map.mpr (h.apart.imp fun {b d} hbd x hx y hy => ?_)⟩
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
    refine ⟨(weight_flip _).trans_le ((weight_push _ d).trans (h.bounded d hd).1),fun x hx => ?_⟩
    rw [region_flip] at hx
    obtain ⟨y,hy,rfl⟩ := region_push hx
    refine (norm_mirror_le m k y).trans ?_
    have := (h.bounded d hd).2 y hy
    linarith
  · rw [region_flip] at hx hy
    obtain ⟨x',hx',rfl⟩ := region_push hx
    obtain ⟨y',hy',rfl⟩ := region_push hy
    rw [(m.mirror_isometry k).dist_eq]
    exact hbd x' hx' y' hy'

/-- The reflected square of an observable times a word on the same side of the plane. -/
theorem echo_le (hH : Held i j ν κ Λ C (2 * n) R A O M) (hV : V.length ≤ n)
    (hS : Spread κ L C R V) {T : ℝ} (hk : |(k:ℝ)| ≤ T * R) (hΛ : 3 * L + T ≤ Λ) (hL : 0 ≤ L)
    (hT : 0 ≤ T) (he : e = 1 ∨ e = -1) (hA : ∀ x ∈ A, e * m.ht x + κ * R ≤ e * k)
    (hB : ∀ d ∈ V, ∀ x ∈ d.region, e * m.ht x + κ * R ≤ e * k)
    (hd : ∀ d ∈ V, ∀ x ∈ d.region, ∀ y ∈ A, κ * R ≤ dist x y) (hO : Continuous O) :
    echo ν m k (fun σ => O σ * value i j ν R V σ) ≤ M := by
  have hR : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have h1 : Spread κ Λ C R (V ++ mirrored (m.mirror k) V) := by
    have h2 := hS.mono le_rfl (show L ≤ Λ by linarith)
    have h3 := (hS.reflect (m := m) hk).mono le_rfl hΛ
    refine ⟨fun b hb => (List.mem_append.mp hb).elim (h2.bounded b) (h3.bounded b),
      List.pairwise_append.mpr ⟨h2.apart,h3.apart,fun b hb d hd x hx y hy => ?_⟩⟩
    obtain ⟨d',hd',rfl⟩ := List.mem_map.mp hd
    rw [region_flip] at hy
    obtain ⟨y',hy',rfl⟩ := region_push hy
    exact mirror_far he (hB b hb x hx) (hB d' hd' y' hy')
  have h2 := hH m k (V ++ mirrored (m.mirror k) V)
    (hk.trans (mul_le_mul_of_nonneg_right (by linarith) hR)) (by
      rcases he with rfl | rfl
      · exact .inl fun x hx => by simpa using hA x hx
      · exact .inr fun x hx => by have := hA x hx; linarith) (by
      simp only [List.length_append,mirrored,List.length_map]
      omega) h1 fun b hb x hx y hy => by
      rcases List.mem_append.mp hb with hb | hb
      · exact ⟨hd b hb x hx y hy,mirror_far he (hB b hb x hx) (hA y hy)⟩
      · obtain ⟨d',hd',rfl⟩ := List.mem_map.mp hb
        rw [region_flip] at hx
        obtain ⟨x',hx',rfl⟩ := region_push hx
        rw [dist_comm,(m.mirror_isometry k).dist_eq]
        exact ⟨mirror_far he (hA y hy) (hB d' hd' x' hx'),hd d' hd' x' hx' y hy⟩
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h2)
  have hV := continuous_value i j ν R V
  have hc : Continuous fun σ => O σ * value i j ν R V σ *
      conj (O (σ ∘ m.mirror k) * value i j ν R V (σ ∘ m.mirror k)) :=
    (hO.mul hV).mul (Complex.continuous_conj.comp ((hO.mul hV).comp (continuous_mirror m k)))
  have h3 : echo ν m k (fun σ => O σ * value i j ν R V σ) = (∫ σ, O σ * value i j ν R V σ *
      conj (O (σ ∘ m.mirror k) * value i j ν R V (σ ∘ m.mirror k)) ∂ν.toMeasure).re :=
    integral_re (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
  rw [h3]
  refine congrArg Complex.re (integral_congr_ae (.of_forall fun σ => ?_))
  simp only [value_append,value_mirrored,map_mul]
  ring

/-- A constant observable is bounded by `Bounded`. -/
theorem held_one (h : ∀ W : List Atom, W.length ≤ n → Spread κ Λ C R W → |mean i j ν R W| ≤ M) :
    Held i j ν κ Λ C n R ∅ (fun _ => 1) M := by
  intro m k V _ _ hV hS _
  simpa only [mean,map_one,mul_one,one_mul] using h V hV hS

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
