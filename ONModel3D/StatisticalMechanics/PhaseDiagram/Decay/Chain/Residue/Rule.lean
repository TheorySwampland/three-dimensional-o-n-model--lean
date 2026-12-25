module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Upper

/-! An ordinary label taken at a double label of the other sign is `2 α` times the ordinary
label at its place, in every word apart from the point: output C2 in one plane,
decay-vanish.md, 四.11. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ε r : ℝ} {p : Space} {L : ℕ}

/-- The reflected square of the residue minus the ordinary label vanishes. -/
theorem gap_echo (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) (hε : 0 < ε)
    (b : Fin 3) (hL : ‖p‖ + 41 * ε < L) : Tendsto (fun R => echo ν (.axis b)
      (between b p (slide p b (33 * ε)) R) (combination i j ν R (gapWord i j ν L ε p R))) atTop (𝓝 0) := by
  have ht : (0:ℝ) < 33 * ε := by positivity
  have hn := slide_norm p b ht.le
  have hap : Apart (8 * ε) p (slide p b (33 * ε)) := ⟨fun h => by
    rw [← h,sub_self,norm_zero] at hn
    linarith,fun l => by
    by_cases hl : l = b
    · right
      rw [hl,slide_self,sub_add_cancel_left,abs_neg,abs_of_pos ht]
      linarith
    · exact .inl (slide_image p b _ l hl)⟩
  have hq : ‖slide p b (33 * ε)‖ ≤ ‖p‖ + 33 * ε := by
    have := norm_le_norm_add_norm_sub' (slide p b (33 * ε)) p
    rwa [norm_sub_rev,hn] at this
  have np := norm_nonneg p
  have hL1 : 1 ≤ L := by
    have : (0:ℝ) < L := by linarith
    exact_mod_cast this
  have h1 := echo_gap (hf.bounded h hij) (hf.positive h hij) hε hL1 (slide_image p b (33 * ε))
    (by rw [hn]; linarith) (by linarith) (by linarith : ‖slide p b (33 * ε)‖ + 2 * ε < L)
  have h2 := gap_limit (hf.expansion h hij) (hf.constant h hij) (hf.positive h hij) hε le_rfl hap (L := L)
    (by linarith) (by linarith)
  have h3 := rigid h hij hf p (slide p b (33 * ε)) (8 * ε) ε L hε (by linarith) hap (by linarith)
    (by linarith)
  have h4 := (h1.add h2).add h3
  simp only [add_zero] at h4
  exact h4.congr fun R => by ring

theorem residue_rule (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) (hε : 0 < ε)
    (hr : 2 * ε ≤ r) {W : List Piece} (hF : Free p r W) (hW : Clear W) (hL : ‖p‖ + 2 * ε < L) (s : Bool) :
    Tendsto (fun R => read i j ν (.well s L ε p :: .pole (!s) p :: W) R -
      2 * coefficient i j ν R * read i j ν (.spot (!s) p :: W) R) atTop (𝓝 0) := by
  -- the sign `false` of the leg
  have key (W : List Piece) (hF : Free p r W) (hW : Clear W) :
      Tendsto (fun R => read i j ν (.well false L ε p :: .pole true p :: W) R -
        2 * coefficient i j ν R * read i j ν (.spot true p :: W) R) atTop (𝓝 0) := by
    obtain ⟨L',hL'⟩ := exists_nat_gt (‖p‖ + 41 * ε)
    obtain ⟨A,B,hA,hp⟩ := hf.positive h hij
    have hcl : Clear (Kind.pieces L' ε p (.residue false true)) := Kind.clear hε (by linarith) _
    have hcl' : Clear (Kind.pieces L' ε p (.single true)) := Kind.clear hε (by linarith) _
    obtain ⟨κ,Λ,D,hκ,h1⟩ := hcl.spread
    obtain ⟨κ',Λ',D',hκ',h1'⟩ := hcl'.spread
    have h2 := slab_free (slab_word (hf.bounded h hij) (hf.slab h hij)) hε hr hW hF
      (T := fun R => gapWord i j ν L' ε p R) (n := 2) (B := max (max D D') (max 1 (2 * B)))
      (Λ := max Λ Λ') (q := fun b => slide p b (33 * ε)) (κ := min κ κ') (lt_min hκ hκ') (by
        filter_upwards [h1,h1',hp,half_small hε] with R g1 g2 g3 g4
        have hα := hA.trans_le g3.1
        have near {x : Site} (hx : x = corner R p) : ‖point R x - p‖ ≤ 3 / 2 * ε := by
          rw [hx]
          exact (Tensor.norm_corner_le g4.1 p).trans (by linarith [g4.2])
        refine ⟨by simp [gapWord],fun t ht => ?_⟩
        simp only [gapWord,List.mem_cons,List.not_mem_nil,or_false] at ht
        rcases ht with rfl | rfl
        · refine ⟨(abs_one (α := ℝ)).trans_le ((le_max_left _ _).trans (le_max_right _ _)),
            by simp [residueWord],Spread.enlarge g1 (min_le_left _ _) (le_max_left _ _)
              ((le_max_left _ _).trans (le_max_left _ _)),fun d hd x hx => ?_⟩
          simp only [residueWord,List.mem_cons,List.not_mem_nil,or_false] at hd
          rcases hd with rfl | rfl
          · exact (well_region hε p (sample_support hx).2).2
          · exact near (Finset.mem_singleton.mp hx)
        · refine ⟨?_,by simp,Spread.enlarge g2 (min_le_right _ _) (le_max_right _ _)
              ((le_max_right _ _).trans (le_max_left _ _)),fun d hd x hx => ?_⟩
          · rw [abs_neg,abs_of_pos (by positivity)]
            exact (mul_le_mul_of_nonneg_left g3.2 two_pos.le).trans ((le_max_right _ _).trans (le_max_right _ _))
          · rw [List.mem_singleton.mp hd] at hx
            exact near (Finset.mem_singleton.mp (Finsupp.support_single_subset hx)))
      (fun b => by rw [slide_self]; linarith) fun b => gap_echo h hij hf hε b hL'
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with R hR
    have hreg {L : ℕ} (hL : ‖p‖ + 2 * ε < L) : tsupport (fun x => well ε (x - p)) ⊆ Metric.ball 0 L :=
      fun x hx => by
        rw [mem_ball_zero_iff]
        linarith [(well_region hε p hx).2,norm_le_norm_sub_add x p]
    rw [combination_mean i j ν R _ (continuous_value i j ν R _),Piece.well,
      read_wave_box hR (hreg hL) (hreg (by linarith : ‖p‖ + 2 * ε < L'))]
    simp only [gapWord,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,← value_append,one_mul,add_zero]
    change mean i j ν R (residueWord L' ε p R ++ W.map (Piece.atom R)) + -(2 * coefficient i j ν R) *
      mean i j ν R ([.site true (corner R p)] ++ W.map (Piece.atom R)) =
        mean i j ν R (residueWord L' ε p R ++ W.map (Piece.atom R)) - 2 * coefficient i j ν R *
          mean i j ν R ([.site true (corner R p)] ++ W.map (Piece.atom R))
    ring
  cases s with
  | false => exact key W hF hW
  | true =>
    have hreg (a : Piece) : a.flip.region = a.region := by cases a <;> rfl
    have hF' : Free p r (W.map Piece.flip) := by
      obtain ⟨n,c,⟨h1,h2⟩,h3⟩ := hF
      refine ⟨n,c,⟨h1,fun a ha => ?_⟩,h3⟩
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      rw [hreg]
      exact h2 b hb
    have hW' : Clear (W.map Piece.flip) := by
      refine ⟨fun a ha => ?_,List.pairwise_map.mpr (hW.2.imp fun {a b} hab => by rwa [hreg,hreg])⟩
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      have := hW.1 b hb
      cases b <;> exact this
    refine (key _ hF' hW').congr fun R => ?_
    rw [← read_flip (.well true L ε p :: .pole (!true) p :: W),← read_flip (.spot (!true) p :: W)]
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
