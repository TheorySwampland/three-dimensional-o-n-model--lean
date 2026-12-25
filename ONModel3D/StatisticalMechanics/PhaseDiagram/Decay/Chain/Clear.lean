module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Kernel

/-! A clear word of pieces is a word of separated labels at every large radius, so its
readings are bounded, and the sum of a sampled window over the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point corner norm_corner_le norm_le_of_apply point_sub point_apply card_box_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L : ℕ} {f : Space → ℝ} {a : Piece} {W : List Piece}

theorem sample_apply (R L : ℕ) (f : Space → ℝ) (x : Site) :
    sample R L f x = if x ∈ box (L * R) then f (point R x) / (R:ℝ)^3 else 0 := by
  classical
  rw [sample,Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

theorem sample_support {x : Site} (hx : x ∈ (sample R L f).support) :
    x ∈ box (L * R) ∧ point R x ∈ tsupport f := by
  rw [Finsupp.mem_support_iff,sample_apply] at hx
  split_ifs at hx with h
  · refine ⟨h,subset_closure fun h0 => hx ?_⟩
    rw [h0,zero_div]
  · exact absurd rfl hx

/-- A sum against a sampled window is a sum over the box. -/
theorem sample_sum {E : Type*} [AddCommMonoid E] (g : Site → ℝ → E) (hg : ∀ x, g x 0 = 0) :
    (sample R L f).sum g = ∑ x ∈ box (L * R), g x (f (point R x) / (R:ℝ)^3) := by
  rw [Finsupp.sum_of_support_subset (s := box (L * R)) _
    (fun x hx => (sample_support hx).1) _ fun x _ => hg x]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [sample_apply,ite_eq_left hx]

theorem weight_sample {K : ℝ} (hK : ∀ x, |f x| ≤ K) (hL : 1 ≤ L) (hR : 1 ≤ R) :
    (sample R L f).sum (fun _ a => |a|) ≤ 27 * L ^ 3 * K := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  rw [sample_sum _ fun _ => abs_zero]
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  calc _ ≤ ∑ x ∈ box (L * R), K / (R:ℝ)^3 := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_div,abs_of_pos (pow_pos hR' 3)]
        gcongr
        exact hK _
    _ = (box (L * R)).card * (K / (R:ℝ)^3) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 27 * L ^ 3 * R ^ 3 * (K / (R:ℝ)^3) := by
        gcongr
        exact card_box_le hL hR
    _ = _ := by field_simp

/-- The distance of two sites controls the distance of the points. -/
theorem norm_point_sub (hR : 0 < R) (x y : Site) : ‖point R x - point R y‖ * R ≤ 2 * dist x y := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  rw [← le_div_iff₀ hR',← point_sub,mul_div_assoc]
  refine norm_le_of_apply (by positivity) fun l => ?_
  rw [point_apply,abs_div,Nat.abs_cast]
  gcongr
  rw [dist_eq_norm]
  exact norm_le_pi_norm (x - y) l

/-- The sites read by a label are close to its region. -/
theorem region_near (hR : 0 < R) {x : Site} (hx : x ∈ (a.atom R).region) :
    ∃ p ∈ a.region, ‖point R x - p‖ ≤ 2 / R := by
  cases a with
  | pole s p =>
    rw [Piece.atom,Atom.region,Finset.mem_singleton] at hx
    exact ⟨p,rfl,hx ▸ norm_corner_le hR p⟩
  | spot s p =>
    have h := Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
    exact ⟨p,rfl,h ▸ norm_corner_le hR p⟩
  | wave s L f =>
    refine ⟨_,(sample_support hx).2,?_⟩
    rw [sub_self,norm_zero]
    positivity

theorem region_compact (ha : a.Regular) : IsCompact a.region := by
  cases a with
  | pole s p => exact isCompact_singleton
  | spot s p => exact isCompact_singleton
  | wave s L f => exact ha.2.1

theorem exists_gap (h1 : ∀ a ∈ W, a.Regular)
    (h2 : W.Pairwise fun a b => Disjoint a.region b.region) :
    ∃ δ : ℝ, 0 < δ ∧ W.Pairwise fun a b => ∀ p ∈ a.region, ∀ q ∈ b.region, δ ≤ dist p q := by
  induction W with
  | nil => exact ⟨1,one_pos,List.Pairwise.nil⟩
  | cons a W ih =>
    obtain ⟨h3,h4⟩ := List.pairwise_cons.mp h2
    obtain ⟨δ,hδ,h5⟩ := ih (fun b hb => h1 b (List.mem_cons_of_mem _ hb)) h4
    have h6 (V : List Piece) (hV : ∀ b ∈ V, b.Regular ∧ Disjoint a.region b.region) :
        ∃ η : ℝ, 0 < η ∧ ∀ b ∈ V, ∀ p ∈ a.region, ∀ q ∈ b.region, η ≤ dist p q := by
      induction V with
      | nil => exact ⟨1,one_pos,by simp⟩
      | cons b V ihV =>
        obtain ⟨η,hη,h7⟩ := ihV fun c hc => hV c (List.mem_cons_of_mem _ hc)
        obtain ⟨h8,h9⟩ := hV b List.mem_cons_self
        obtain ⟨κ,hκ,h10⟩ := h9.exists_cthickenings
          (region_compact (h1 a List.mem_cons_self)) (region_compact h8).isClosed
        refine ⟨min η κ,lt_min hη hκ,fun c hc p hp q hq => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · refine (min_le_right _ _).trans (le_of_not_gt fun h => ?_)
          exact disjoint_left.mp h10
            (mem_cthickening_of_dist_le q p κ _ hp (by rw [dist_comm]; exact h.le))
            (self_subset_cthickening _ hq)
        · exact (min_le_left _ _).trans (h7 c hc p hp q hq)
    obtain ⟨η,hη,h7⟩ := h6 W fun b hb => ⟨h1 b (List.mem_cons_of_mem _ hb),h3 b hb⟩
    exact ⟨min δ η,lt_min hδ hη,List.pairwise_cons.mpr
      ⟨fun b hb p hp q hq => (min_le_right _ _).trans (h7 b hb p hp q hq),
        h5.imp fun h p hp q hq => (min_le_left _ _).trans (h p hp q hq)⟩⟩

theorem exists_size (h1 : ∀ a ∈ W, a.Regular) :
    ∃ L C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ a ∈ W, (a.atom R).weight ≤ C ∧
      ∀ x ∈ (a.atom R).region, ‖x‖ ≤ L * R := by
  have h2 (a : Piece) (ha : a.Regular) : ∃ L C : ℝ, ∀ R : ℕ, 1 ≤ R → (a.atom R).weight ≤ C ∧
      ∀ x ∈ (a.atom R).region, ‖x‖ ≤ L * R := by
    obtain ⟨D,hD⟩ := (region_compact ha).isBounded.exists_norm_le
    have hx (R : ℕ) (hR : 1 ≤ R) (x : Site) (hx : x ∈ (a.atom R).region) :
        ‖x‖ ≤ (D + 2) * R := by
      have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
      obtain ⟨p,hp,h3⟩ := region_near hR hx
      have h4 : ‖point R x‖ ≤ D + 2 := by
        have h5 := norm_le_norm_sub_add (point R x) p
        have h6 : (2:ℝ) / R ≤ 2 := div_le_self two_pos.le hR'
        linarith [hD p hp]
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg ((norm_nonneg _).trans h4)
        (by positivity))).mpr fun l => ?_
      have h5 := (Tensor.abs_apply_le (point R x) l).trans h4
      rwa [point_apply,abs_div,Nat.abs_cast,div_le_iff₀ (by positivity)] at h5
    cases a with
    | pole s p => exact ⟨D+2,1,fun R hR => ⟨le_rfl,hx R hR⟩⟩
    | spot s p => exact ⟨D+2,1,fun R hR => ⟨by simp [Piece.atom,Atom.weight],hx R hR⟩⟩
    | wave s L f =>
      obtain ⟨K,hK⟩ := ha.2.1.exists_bound_of_continuous ha.1
      rcases Nat.eq_zero_or_pos L with rfl | hL
      · refine ⟨D+2,27 * (1:ℕ) ^ 3 * K,fun R hR => ⟨?_,hx R hR⟩⟩
        have h3 : sample R 0 f = 0 := by
          ext x
          rw [sample_apply]
          split_ifs with h
          · have h4 : f (point R x) = 0 := image_eq_zero_of_notMem_tsupport fun h5 => by
              have := ha.2.2 h5
              simp at this
            rw [h4,zero_div]
            rfl
          · rfl
        have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
        simp only [Piece.atom,Atom.weight,h3,Finsupp.sum_zero_index]
        positivity
      · exact ⟨D+2,_,fun R hR => ⟨weight_sample hK hL hR,hx R hR⟩⟩
  induction W with
  | nil => exact ⟨0,0,by simp⟩
  | cons a W ih =>
    obtain ⟨L,C,h3⟩ := ih fun b hb => h1 b (List.mem_cons_of_mem _ hb)
    obtain ⟨L',C',h4⟩ := h2 a (h1 a List.mem_cons_self)
    refine ⟨max L L',max C C',fun R hR b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · obtain ⟨h5,h6⟩ := h4 R hR
      exact ⟨h5.trans (le_max_right _ _),fun x hx => (h6 x hx).trans (by gcongr; exact le_max_right _ _)⟩
    · obtain ⟨h5,h6⟩ := h3 R hR b hb
      exact ⟨h5.trans (le_max_left _ _),fun x hx => (h6 x hx).trans (by gcongr; exact le_max_left _ _)⟩

/-- A clear word is a word of separated labels at every large radius. -/
theorem Clear.spread (h : Clear W) : ∃ δ L C : ℝ, 0 < δ ∧
    ∀ᶠ R : ℕ in atTop, Spread δ L C R (W.map (Piece.atom R)) := by
  obtain ⟨δ,hδ,h1⟩ := exists_gap h.1 h.2
  obtain ⟨L,C,h2⟩ := exists_size h.1
  refine ⟨δ / 4,L,C,by positivity,?_⟩
  obtain ⟨R₀,hR₀⟩ := exists_nat_ge (8 / δ)
  filter_upwards [eventually_ge_atTop (max R₀ 1)] with R hR
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hR' : (0:ℝ) < R := by exact_mod_cast hR1
  have hR2 : 8 / δ ≤ R := hR₀.trans (by exact_mod_cast (le_max_left _ _).trans hR)
  refine ⟨fun b hb => ?_,?_⟩
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact h2 R hR1 a ha
  · refine List.pairwise_map.mpr (h1.imp fun {a b} hab x hx y hy => ?_)
    obtain ⟨p,hp,h3⟩ := region_near hR1 hx
    obtain ⟨q,hq,h4⟩ := region_near hR1 hy
    have h5 := hab p hp q hq
    have h6 := norm_point_sub hR1 x y
    have h7 : dist p q ≤ ‖point R x - p‖ + ‖point R x - point R y‖ + ‖point R y - q‖ := by
      rw [dist_eq_norm]
      calc ‖p - q‖ = ‖-(point R x - p) + (point R x - point R y) + (point R y - q)‖ := by
            congr 1
            abel
        _ ≤ _ := (norm_add₃_le).trans (by rw [norm_neg])
    have h8 : 4 / (R:ℝ) ≤ δ / 2 := by
      rw [div_le_iff₀ hR']
      rw [div_le_iff₀ hδ] at hR2
      linarith
    have h9 : δ / 2 ≤ ‖point R x - point R y‖ := by
      have h10 : (2:ℝ) / R + 2 / R = 4 / R := by ring
      linarith
    nlinarith

/-- The readings of a clear word are bounded. -/
theorem Bounded.read (hb : Bounded i j ν) (h : Clear W) :
    ∃ M : ℝ, ∀ᶠ R : ℕ in atTop, |read i j ν W R| ≤ M := by
  obtain ⟨δ,L,C,hδ,h1⟩ := h.spread
  obtain ⟨M,R₀,h2⟩ := hb W.length δ L C hδ
  refine ⟨M,?_⟩
  filter_upwards [h1,eventually_ge_atTop R₀] with R h3 h4
  exact h2 R h4 _ (List.length_map _).le h3

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
