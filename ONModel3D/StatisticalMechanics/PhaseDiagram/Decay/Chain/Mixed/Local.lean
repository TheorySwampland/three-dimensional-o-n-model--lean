module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Residual

/-! The residual is a bounded linear combination of short, separated words,
supported in the same small ball as the magnetic well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {L R n : ℕ} {p : Space} {ε K M B : ℝ} {f g : Fin N → ℝ} {x : Site} {w : Site →₀ ℝ}
  {b : Bool} {A : Finset Site}

theorem Context.multiplier_bound (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : ∑ c ∈ Finset.univ.erase i, g c ^ 2 = 1) (b : Bool) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ R in atTop, |multiplier i j ν R b f g| ≤ C := by
  obtain ⟨D,hD⟩ := (H.free.positive H.state H.ne).norm_le
  have h := skew_bounds hf hg.le
  refine ⟨2 * max D 1,by linarith [le_max_right D 1],?_⟩
  filter_upwards [hD] with R hR
  rw [multiplier,abs_mul,abs_of_nonneg h.1]
  refine mul_le_mul h.2 ?_ (abs_nonneg _) zero_le_two
  split_ifs
  · exact hR.trans (le_max_left _ _)
  · rw [abs_one]
    exact le_max_right _ _

theorem residual_fits (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : ∑ c ∈ Finset.univ.erase i, g c ^ 2 = 1) (hn : 2 ≤ n) (hx : x ∈ A)
    (hw : (w.sum fun _ r => |r|) ≤ M) (hc : |multiplier i j ν R b f g| ≤ B)
    (hs : ∀ y ∈ w.support, y ∈ A ∧ K * R ≤ dist y x) (ha : ∀ y ∈ A, ‖y‖ ≤ (L:ℝ) * R) :
    Expression i j ν R (Fits i K L R n A) (M + B) (residual i j ν R b f g w x) := by
  let d : Label N := ⟨b,g,x⟩
  have hd : d.Good i := ⟨hg.le,fun _ => hg⟩
  have h1 : Expression i j ν R (Fits i K L R n A) M
      (fun σ => wave i j ν R f w σ * value i j ν R [d] σ) := by
    refine ⟨Site,w.support,w,fun y => [leg f y,d],hw,fun y hy => ?_,fun σ => ?_⟩
    · refine ⟨hn,⟨?_,?_,?_⟩,?_⟩
      · intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl | rfl
        · exact ⟨hf,by simp [leg]⟩
        · exact hd
      · intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl | rfl
        · exact ha _ (hs _ hy).1
        · exact ha _ hx
      · simpa [leg,d] using (hs _ hy).2
      · intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl | rfl
        · exact (hs _ hy).1
        · exact hx
    · simp only [wave,Finset.sum_mul,mul_assoc,value_cons]
  have h2 : Fits i K L R n A (relic b g x) := by
    cases b
    · exact ⟨Nat.zero_le _,⟨by simp [relic],by simp [relic],by simp [relic]⟩,by simp [relic]⟩
    · refine ⟨show 1 ≤ n by omega,⟨fun e he => ?_,fun e he => ?_,by simp [relic]⟩,fun e he => ?_⟩
      · rw [List.mem_singleton.mp he]
        exact ⟨hg.le,by simp [leg]⟩
      · rw [List.mem_singleton.mp he]
        exact ha _ hx
      · rw [List.mem_singleton.mp he]
        exact hx
  have h3 := h1.add (Expression.single i j ν R (-(multiplier i j ν R b f g)) h2
    ((abs_neg _).trans_le hc))
  unfold residual
  simpa only [sub_eq_add_neg,Complex.ofReal_neg,neg_mul,d] using h3

/-- The lattice sites used by the well and the central label. -/
def patch (L : ℕ) (ε : ℝ) (p : Space) (R : ℕ) :=
  insert (corner R p) (shell L ε p R).support

theorem patch_near (hε : 0 < ε) (hR : 1 ≤ R) (hd : 2 / (R:ℝ) ≤ ε / 2)
    (hx : x ∈ patch L ε p R) : ‖point R x - p‖ ≤ 3 / 2 * ε := by
  rcases Finset.mem_insert.mp hx with rfl | hw
  · exact (Tensor.norm_corner_le hR p).trans (by linarith)
  · exact (well_region hε p (sample_support hw).2).2

theorem Context.local_residual (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : ∑ c ∈ Finset.univ.erase i, g c ^ 2 = 1)
    (b : Bool) (hε : 0 < ε) (hp : ‖p‖ + 2 * ε < L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ R : ℕ in atTop, Expression i j ν R
      (Fits i (ε / 8) L R 2 (patch L ε p R)) C
        (residual i j ν R b f g (shell L ε p R) (corner R p)) := by
  obtain ⟨B,hB,h1⟩ := H.multiplier_bound hf hg b
  obtain ⟨M,hM,h2⟩ := exists_well_weight
  refine ⟨M * ε + B,by linarith [mul_pos hM hε],?_⟩
  filter_upwards [h1,h2 ε true L p hε,half_small hε] with R h3 h4 h5
  refine residual_fits hf hg le_rfl (Finset.mem_insert_self _ _) h4 h3 (fun y hy => ?_) (fun y hy => ?_)
  · refine ⟨Finset.mem_insert_of_mem hy,dist_lower h5.1 ?_⟩
    have h6 := (well_region hε p (sample_support hy).2).1
    linarith [norm_sub_le_norm_sub_add_norm_sub (point R y) (point R (corner R p)) p,
      Tensor.norm_corner_le h5.1 p,h5.2]
  · exact site_norm h5.1 (by linarith [patch_near hε h5.1 h5.2 hy,norm_le_norm_sub_add (point R y) p])


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
