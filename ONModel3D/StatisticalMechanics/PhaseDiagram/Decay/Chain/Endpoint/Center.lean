module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Lattice
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Change

/-! A window whose centre moves inside one cell of the lattice changes the two-point
function of the residues little, uniformly in the position of the other residue near a
fixed point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point corner norm_corner_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p q : Space} {ε : ℝ} {L : ℕ}

theorem near_well (hε : 0 < ε) (L : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ R : ℕ, 1 ≤ R → ∀ (s : Bool)
    (q q' : Space), ‖q' - q‖ ≤ 4 / R →
      Near K R (.wave s (sample R L fun x => well ε (x - q'))) (.well s L ε q) := by
  obtain ⟨C,hC,hw⟩ := exists_well_bound
  refine ⟨max 1 (27 * (max L 1 : ℕ) ^ 3 * (C / ε ^ 2)),le_max_left _ _,fun R hR s q q' hq => ⟨?_,?_⟩⟩
  · refine le_max_of_le_right ?_
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · rw [Atom.weight,sample_sum _ fun _ => abs_zero]
      have hb : box (0 * R) = {0} := by
        ext x
        rw [Finset.mem_singleton,Pressure.box_mem_iff]
        simp only [zero_mul,Nat.cast_zero,neg_zero]
        exact ⟨fun h => funext fun l => le_antisymm (h l).2 (h l).1,fun h l => by simp [h]⟩
      rw [hb,Finset.sum_singleton,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (R:ℝ)^3)]
      have hR' : (1:ℝ) ≤ (R:ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hR)
      refine (div_le_self (abs_nonneg _) hR').trans ((hw ε hε _).trans ?_)
      have : 0 ≤ C / ε ^ 2 := by positivity
      norm_num
      linarith
    · refine (weight_sample (hw ε hε <| · - q') hL hR).trans ?_
      gcongr
      exact le_max_left _ _
  · intro x hx
    refine ⟨point R x + (q - q'),?_,?_⟩
    · have h1 : point R x ∈ tsupport fun x => well ε (x - q') := (sample_support hx).2
      have h2 (q : Space) : tsupport (fun x => well ε (x - q)) = (· - q) ⁻¹' tsupport (well ε) :=
        tsupport_comp_eq_preimage (well ε) (Homeomorph.subRight q)
      change _ ∈ tsupport fun x => well ε (x - q)
      rw [h2,mem_preimage] at h1 ⊢
      rwa [show point R x + (q - q') - q = point R x - q' by abel]
    · rwa [show point R x - (point R x + (q - q')) = q' - q by abel]

theorem near_pole {K : ℝ} (hK : 1 ≤ K) {R : ℕ} (hR : 1 ≤ R) (s : Bool) {q q' : Space}
    (h : ‖q' - q‖ ≤ 2 / R) : Near K R (.pole s (corner R q')) (.pole s q) := by
  refine ⟨hK,fun x hx => ⟨q,rfl,?_⟩⟩
  rw [Finset.mem_singleton.mp hx]
  calc _ = ‖(point R (corner R q') - q') + (q' - q)‖ := by congr 1; abel
    _ ≤ 2 / R + 2 / R := (norm_add_le _ _).trans (add_le_add (norm_corner_le hR q') h)
    _ = 4 / R := by ring

theorem center_move (hb : Bounded i j ν) (hε : 0 < ε) (hpq : 4 * ε < ‖p - q‖)
    (Lp : ‖p‖ + 3 * ε < L) (Lq : ‖q‖ + 3 * ε < L) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℕ in atTop, ∀ p' q' : Space, corner R p' = corner R p → ‖q' - q‖ ≤ 2 / R →
      |link i j ν L ε R p' q' - link i j ν L ε R p q'| ≤ η := by
  obtain ⟨K,hK,h1⟩ := near_well hε L
  have hd : Disjoint (closedBall p (3 / 2 * ε)) (closedBall q (3 / 2 * ε)) :=
    disjoint_ball (by linarith)
  have hc : Clear ([] ++ (Piece.well false L ε p) :: [.pole true p,.well true L ε q,.pole false q]) := by
    have h2 := (Kind.clear hε (by linarith : ‖p‖ + 2 * ε < L) (.residue false true)).append
      (Kind.clear hε (by linarith : ‖q‖ + 2 * ε < L) (.residue true false))
      fun a ha b hb => hd.mono (Kind.inside hε L _ a ha) (Kind.inside hε L _ b hb)
    exact h2
  obtain ⟨M,hM,h2⟩ := swap_small hb hc K hK
  have h3 := window_move hε L L (η := η / M) (by positivity)
  filter_upwards [h2,h3,eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 / ε)] with R h4 h5 hR hR2 p' q' hp hq
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h6 := corner_near hR hp
  have h7 : 4 / (R:ℝ) ≤ ε := by
    rw [div_le_iff₀ hR']
    rw [div_le_iff₀ hε] at hR2
    linarith
  have h8 := h4 [] [.pole true (corner R p),.wave true (sample R L fun x => well ε (x - q')),
    .pole false (corner R q')] false (sample R L fun x => well ε (x - p'))
    (sample R L fun x => well ε (x - p)) .nil
    (.cons (near_pole hK hR true (by rw [sub_self,norm_zero]; positivity))
      (.cons (h1 R hR true q q' (hq.trans (by gcongr; norm_num)))
        (.cons (near_pole hK hR false hq) .nil)))
    (h1 R hR false p p' h6) (h1 R hR false p p (by rw [sub_self,norm_zero]; positivity))
  have h9 := h5 p' p (Equiv.refl Site) false (by
    have := norm_le_norm_sub_add p' p
    linarith) (by linarith) (fun x => by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [Equiv.refl_apply,show point R x - p - (point R x - p') = p' - p by abel]
      exact h6)
  have h10 : (sample R L fun x => well ε (x - p')).mapDomain (Equiv.refl Site) =
      sample R L fun x => well ε (x - p') := Finsupp.mapDomain_id
  rw [h10] at h9
  have h11 (p' : Space) (hp : corner R p' = corner R p) : link i j ν L ε R p' q' =
      mean i j ν R ([] ++ .wave false (sample R L fun x => well ε (x - p')) ::
        [.pole true (corner R p),.wave true (sample R L fun x => well ε (x - q')),
          .pole false (corner R q')]) := by
    rw [link,read,← hp]
    rfl
  rw [h11 p' hp,h11 p rfl]
  refine h8.trans ((mul_le_mul_of_nonneg_left h9 hM.le).trans_eq ?_)
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
