module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Grid
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Slab

/-! A word is harmonic in every ordinary label away from the other labels, item 4 of the
survey: `calm` is uniform by compactness of the configurations of separated points, and the
windows of a word are expanded over their sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point point_sub)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {L : ℕ} {φ : Space → ℝ} {δ Λ η : ℝ}

/-- Configurations of separated points away from a set. -/
def separated (m : ℕ) (δ Λ : ℝ) (T : Set Space) : Set (Fin m → Space) :=
  {p | (∀ l, ‖p l‖ ≤ Λ) ∧ (∀ l l', l ≠ l' → δ ≤ ‖p l - p l'‖) ∧ ∀ l, ∀ y ∈ T, δ ≤ dist (p l) y}

theorem separated_compact (m : ℕ) (δ Λ : ℝ) (T : Set Space) : IsCompact (separated m δ Λ T) := by
  have hc (l : Fin m) : Continuous fun p : Fin m → Space => p l := continuous_apply l
  have h1 : IsClosed (separated m δ Λ T) := by
    simp only [separated,ofPred_and,ofPred_forall]
    refine (isClosed_iInter fun l => isClosed_le (hc l).norm continuous_const).inter
      ((isClosed_iInter fun l => isClosed_iInter fun l' => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((hc l).sub (hc l')).norm).inter
          (isClosed_iInter fun l => isClosed_iInter fun y => isClosed_iInter fun _ =>
            isClosed_le continuous_const ((hc l).dist continuous_const)))
  refine IsCompact.of_isClosed_subset (isCompact_closedBall 0 |Λ|) h1 fun p hp => ?_
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (abs_nonneg Λ)]
  exact fun l => (hp.1 l).trans (le_abs_self Λ)

/-- One bound for all words of labels at separated sites with fixed kinds. -/
theorem row_quiet (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hb : Bounded i j ν)
    (hw : SlabWord i j ν) (hK : Tensor.IsNewtonian i j ν fun n => n) (hL : 1 ≤ L)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 L) (hδ : 0 < δ)
    (hη : 0 < η) (Λ : ℝ) (m : ℕ) (K : Fin m → Bool × Bool) :
    ∀ᶠ R : ℕ in atTop, ∀ (s : Bool) (x : Fin m → Site),
      (fun l => point R (x l)) ∈ separated m δ Λ (tsupport φ) →
        |mean i j ν R ((Piece.wave s L (laplacian φ)).atom R :: row K x)| ≤ η := by
  have h1 : {z : ℕ × (Fin m → Space) | ∀ (s : Bool) (x : Fin m → Site),
      (∀ l, point z.1 (x l) = z.2 l) →
        |mean i j ν z.1 ((Piece.wave s L (laplacian φ)).atom z.1 :: row K x)| ≤ η} ∈
          atTop ×ˢ 𝓝ˢ (separated m δ Λ (tsupport φ)) := by
    refine (separated_compact m δ Λ _).mem_prod_nhdsSet_of_forall fun p hp => ?_
    refine calm h hij hb hw hK hL (fun l l' hl => ?_) hφ hc hs (fun l hl => ?_) η hη
    · by_contra h2
      have h3 := hp.2.1 l l' h2
      rw [hl,sub_self,norm_zero] at h3
      linarith
    · have h3 := hp.2.2 l _ hl
      rw [dist_self] at h3
      linarith
  filter_upwards [Eventually.curry h1] with R hR s x hx
  exact hR.self_of_nhdsSet _ hx s x fun _ => rfl

theorem marks_row (V : List (Bool × Bool × Site)) : V.map mark =
    row (fun l : Fin V.length => ((V.get l).1,(V.get l).2.1)) fun l => (V.get l).2.2 := by
  rw [row]
  conv_lhs => rw [← List.ofFn_get V,List.map_ofFn]
  rfl

theorem mem_mark (v : Bool × Bool × Site) : v.2.2 ∈ (mark v).region := by
  obtain ⟨t,s,y⟩ := v
  cases t <;> simp [mark,Atom.region,Atom.site]

theorem null_word (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hb : Bounded i j ν)
    (hw : SlabWord i j ν) (hK : Tensor.IsNewtonian i j ν fun n => n) : NullWord i j ν := by
  intro n s L φ δ Λ C η hφ hc hs hδ hη
  let η' := η / max C 1 ^ n
  have hC : 1 ≤ max C 1 := le_max_right _ _
  have hη' : 0 < η' := by positivity
  have hs' : tsupport φ ⊆ ball 0 ((L + 1 : ℕ) : ℝ) :=
    hs.trans (ball_subset_ball (by push_cast; linarith))
  have h1 : ∀ᶠ R : ℕ in atTop, ∀ (m : Fin (n + 1)) (K : Fin m → Bool × Bool) (s : Bool)
      (x : Fin m → Site), (fun l => point R (x l)) ∈ separated m δ (2 * Λ) (tsupport φ) →
        |mean i j ν R ((Piece.wave s (L + 1) (laplacian φ)).atom R :: row K x)| ≤ η' :=
    eventually_all.mpr fun m => eventually_all.mpr fun K =>
      row_quiet h hij hb hw hK (Nat.le_add_left 1 L) hφ hc hs' hδ hη' _ m K
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp (h1.and (eventually_ge_atTop 1))
  refine ⟨R₀,fun R hR W hn hS hd => ?_⟩
  obtain ⟨h2,hR1⟩ := hR₀ R hR
  have hR' : (0:ℝ) < R := by exact_mod_cast hR1
  have hbox : (Piece.wave s L (laplacian φ)).atom R = (Piece.wave s (L + 1) (laplacian φ)).atom R :=
    congrArg (Atom.wave s) (sample_box hR1 ((tsupport_laplacian φ).trans hs)
      ((tsupport_laplacian φ).trans hs'))
  have h3 (V : List Atom) : mean i j ν R ((Piece.wave s L (laplacian φ)).atom R :: V) =
      against i j ν R (value i j ν R [(Piece.wave s (L + 1) (laplacian φ)).atom R]) V := by
    rw [hbox]
    simp only [mean,against,value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rw [h3]
  refine (expand_bound (continuous_value i j ν R _) n hη'.le (fun V hV hVs hVW => ?_) hn hS).trans ?_
  · rw [← h3,hbox,marks_row]
    refine h2 ⟨V.length,Nat.lt_succ_of_le hV⟩ _ s _ ⟨fun l => ?_,fun l l' hl => ?_,fun l y hy => ?_⟩
    · have h4 := (hVs.bounded _ (List.mem_map_of_mem (List.get_mem V l))).2 _ (mem_mark _)
      have h5 := norm_point_sub hR1 (V.get l).2.2 0
      rw [dist_zero_right,show point R 0 = 0 by ext; simp [Tensor.point_apply],sub_zero] at h5
      nlinarith
    · have h4 := List.pairwise_iff_get.mp (List.pairwise_map.mp hVs.apart)
      have h5 : δ * R ≤ dist (V.get l).2.2 (V.get l').2.2 := by
        rcases lt_or_gt_of_ne hl with h6 | h6
        · exact h4 l l' h6 _ (mem_mark _) _ (mem_mark _)
        · rw [dist_comm]
          exact h4 l' l h6 _ (mem_mark _) _ (mem_mark _)
      have h6 := norm_site_le hR1 ((V.get l).2.2 - (V.get l').2.2)
      rw [← dist_eq_norm,point_sub] at h6
      exact le_of_mul_le_mul_right (h5.trans h6) hR'
    · obtain ⟨d,hd1,hd2⟩ := hVW _ (List.get_mem V l)
      exact hd d hd1 _ hd2 y hy
  · calc _ ≤ max C 1 ^ n * η' := by gcongr
      _ = η := by
        simp only [η']
        field_simp

/-- Item 4 of the survey. -/
theorem null_of_word (hn : NullWord i j ν) : Null i j ν := by
  intro W s L φ hW hφ hc hs hd
  obtain ⟨δ,Λ,C,hδ,h1⟩ := hW.spread
  obtain ⟨γ,hγ,h2⟩ := exists_gap (W := .wave s L φ :: W)
    (List.forall_mem_cons.mpr ⟨⟨hφ.continuous,hc,hs⟩,hW.1⟩) (List.pairwise_cons.mpr ⟨hd,hW.2⟩)
  have h3 := (List.pairwise_cons.mp h2).1
  refine Metric.tendsto_atTop.mpr fun η hη => ?_
  obtain ⟨R₀,hR₀⟩ := hn W.length s L φ (min δ (γ / 2)) Λ C (η / 2) hφ hc hs (by positivity)
    (half_pos hη)
  obtain ⟨R₁,hR₁⟩ := exists_nat_ge (4 / γ)
  obtain ⟨R₂,hR₂⟩ := eventually_atTop.mp h1
  refine ⟨max (max R₀ R₁) (max R₂ 1),fun R hR => ?_⟩
  have hR1 : 1 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hR' : (0:ℝ) < R := by exact_mod_cast hR1
  have h4 : 2 / (R:ℝ) ≤ γ / 2 := by
    have h5 : 4 / γ ≤ (R:ℝ) := hR₁.trans (by
      exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hR)
    rw [div_le_iff₀ hR']
    rw [div_le_iff₀ hγ] at h5
    linarith
  have h6 := hR₂ R (((le_max_left _ _).trans (le_max_right _ _)).trans hR)
  rw [Real.dist_eq,sub_zero]
  refine lt_of_le_of_lt (hR₀ R (((le_max_left _ _).trans (le_max_left _ _)).trans hR)
    (W.map (Piece.atom R)) (by simp) (h6.mono (min_le_left _ _) le_rfl) fun a ha x hx y hy => ?_)
      (half_lt_self hη)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  obtain ⟨p,hp,h7⟩ := region_near hR1 hx
  have h8 := h3 b hb y hy p hp
  have h9 := dist_triangle y (point R x) p
  rw [dist_eq_norm (point R x)] at h9
  rw [dist_comm]
  refine (min_le_right _ _).trans ?_
  linarith

theorem null (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hb : Bounded i j ν)
    (hf : IsFree i j ν) : Null i j ν :=
  null_of_word (null_word h hij hb (slab_word hb (slab h hb)) hf.newton)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
