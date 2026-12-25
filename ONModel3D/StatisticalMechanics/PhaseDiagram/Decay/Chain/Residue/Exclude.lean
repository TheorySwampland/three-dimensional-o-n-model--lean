module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Free
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Wave

/-! An ordinary label taken at a double label of the same sign gives zero in every word: the
reflected square of the two labels is the word of `ExcludePair`, item 8 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ε : ℝ} {p q : Space} {L R : ℕ}

/-- The point `p` moved by `t` along the axis `b`. -/
def slide (p : Space) (b : Fin 3) (t : ℝ) : Space := WithLp.toLp 2 fun l => if l = b then p l + t else p l

theorem slide_self (p : Space) (b : Fin 3) (t : ℝ) : slide p b t b = p b + t := by simp [slide]

theorem slide_image (p : Space) (b : Fin 3) (t : ℝ) : IsImage b p (slide p b t) := fun l hl => by
  simp [slide,hl]

theorem slide_norm (p : Space) (b : Fin 3) {t : ℝ} (ht : 0 ≤ t) : ‖p - slide p b t‖ = t := by
  rw [EuclideanSpace.norm_eq,Finset.sum_eq_single b (fun l _ hl => by simp [slide,hl]) (by simp),
    PiLp.sub_apply,slide_self,sub_add_cancel_left,norm_neg,Real.norm_eq_abs,sq_abs,Real.sqrt_sq ht]

/-- The two labels of one sign at a point. -/
def twinWord (L : ℕ) (ε : ℝ) (p : Space) (s : Bool) (R : ℕ) : List Atom :=
  [.wave s (shell L ε p R),.pole s (corner R p)]

/-- The reflected square of the two labels. -/
theorem echo_twin (hb : Bounded i j ν) (he : ExcludePair i j ν) (hε : 0 < ε) (hL : 1 ≤ L)
    {b : Fin 3} (s : Bool) (hp : ‖p‖ + 11 * ε < L) :
    Tendsto (fun R => echo ν (.axis b) (between b p (slide p b (9 * ε)) R)
      (combination i j ν R [(1,twinWord L ε p s R)])) atTop (𝓝 0) := by
  have hn := slide_norm p b (t := 9 * ε) (by positivity)
  set q := slide p b (9 * ε)
  have him : IsImage b p q := slide_image p b _
  have hq : ‖q‖ + 2 * ε < L := by
    have := norm_le_norm_add_norm_sub' q p
    rw [norm_sub_rev,hn] at this
    linarith
  have hap : Apart (2 * ε) p q := ⟨fun h => by
    rw [h,sub_self,norm_zero] at hn
    linarith,fun l => by
    by_cases hl : l = b
    · right
      rw [hl,slide_self,sub_add_cancel_left,abs_neg,abs_of_pos (by positivity)]
      linarith
    · exact .inl (him l hl)⟩
  have h1 : Tendsto (fun R => mean i j ν R (twinWord L ε p s R ++ twinWord L ε q (!s) R)) atTop
      (𝓝 0) := by
    cases s with
    | true => exact he p q (2 * ε) ε L hε le_rfl hap (by linarith) hq
    | false =>
      refine (he q p (2 * ε) ε L hε le_rfl hap.symm hq (by linarith)).congr fun R => ?_
      exact mean_append_comm (twinWord L ε q true R) (twinWord L ε p false R)
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [carried_word hb hε hL (max ‖p‖ ‖q‖) (half_pos hη),eventually_ge_atTop 1,
    (Metric.tendsto_nhds.mp h1) (η / 2) (half_pos hη)] with R h2 hR h3
  have h4 := h2 p q p _ (!s) _ [.pole (!s) (corner R q)] _ (.wave s (shell L ε p R))
    (.pole s (corner R p)) (by linarith) hq (le_max_right _ _) (le_max_left _ _)
    (by rw [hn]; linarith) (mirror_carries him hR) ⟨!s,.inl rfl⟩ ⟨s,.inl rfl⟩ ⟨s,rfl⟩
    (List.Sublist.refl _) (List.Sublist.refl _)
  have h5 : (Normal.axis b).mirror (between b p q R) (corner R p) = corner R q := mirror_corner him R
  have h6 : echo ν (.axis b) (between b p q R) (combination i j ν R [(1,twinWord L ε p s R)]) =
      mean i j ν R (twinWord L ε p s R ++ .wave (!s) ((shell L ε p R).mapDomain
        (mirrorPerm b (between b p q R))) :: [.pole (!s) (corner R q)]) := by
    rw [echo_combination]
    simp only [twinWord,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,mirrored,Atom.push,
      Atom.flip,h5,one_mul,add_zero,mirrorPerm,Function.Involutive.coe_toPerm]
  rw [Real.dist_eq,sub_zero] at h3 ⊢
  rw [h6]
  have h7 := abs_sub_abs_le_abs_sub (mean i j ν R (twinWord L ε p s R ++ .wave (!s)
    ((shell L ε p R).mapDomain (mirrorPerm b (between b p q R))) :: [.pole (!s) (corner R q)]))
      (mean i j ν R (twinWord L ε p s R ++ twinWord L ε q (!s) R))
  have h8 := h7.trans h4
  linarith

/-- Item 8 of the survey for every word. -/
theorem exclude (hb : Bounded i j ν) (hw : SlabWord i j ν) (he : ExcludePair i j ν) :
    Exclude i j ν := by
  intro W p r ε s L hε hr hF hW hp
  obtain ⟨L',hL'⟩ := exists_nat_gt (max (‖p‖ + 11 * ε) 1)
  have hp' : ‖p‖ + 11 * ε < L' := (le_max_left _ _).trans_lt hL'
  have hL1 : 1 ≤ L' := by exact_mod_cast ((le_max_right _ _).trans_lt hL').le
  have hcl : Clear (Kind.pieces L' ε p (.residue s s)) := Kind.clear hε (by linarith) _
  obtain ⟨κ,Λ,B,hκ,h1⟩ := hcl.spread
  have hmem (R : ℕ) (hR : 1 ≤ R) (hR2 : 2 / (R:ℝ) ≤ 3 / 2 * ε) : ∀ d ∈ twinWord L' ε p s R,
      ∀ x ∈ d.region, ‖point R x - p‖ ≤ 3 / 2 * ε := by
    intro d hd x hx
    simp only [twinWord,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl
    · exact (well_region hε p (sample_support hx).2).2
    · rw [Finset.mem_singleton.mp hx]
      exact (Tensor.norm_corner_le hR p).trans hR2
  have h2 := slab_free hw hε hr hW hF (T := fun R => [(1,twinWord L' ε p s R)]) (n := 2)
    (B := max B 1) (Λ := Λ) (q := fun b => slide p b (9 * ε)) hκ (by
      filter_upwards [h1,(tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).eventually_le_const
        (by positivity : (0:ℝ) < 3 / 2 * ε),eventually_ge_atTop 1] with R h1 h2 hR
      refine ⟨by simp,fun t ht => ?_⟩
      rw [List.mem_singleton.mp ht]
      exact ⟨(abs_one (α := ℝ)).trans_le (le_max_right _ _),by simp [twinWord],
        Spread.enlarge h1 le_rfl le_rfl (le_max_left _ _),hmem R hR h2⟩)
    (fun b => by rw [slide_self]; linarith) fun b => echo_twin hb he hε hL1 s hp'
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hreg : tsupport (fun x => well ε (x - p)) ⊆ ball 0 L ∧
      tsupport (fun x => well ε (x - p)) ⊆ ball 0 L' := by
    refine ⟨fun x hx => ?_,fun x hx => ?_⟩ <;>
    · have h3 := (well_region hε p hx).2
      rw [mem_ball_zero_iff]
      linarith [norm_le_norm_sub_add x p]
  rw [Piece.well,read_wave_box hR hreg.1 hreg.2,combination_single]
  simp only [← value_append]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
