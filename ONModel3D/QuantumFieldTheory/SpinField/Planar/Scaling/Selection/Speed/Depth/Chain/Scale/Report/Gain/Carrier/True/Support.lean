module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Face
import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Area
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The inner logarithmic integral of a set of cells reads the letters
in the set and the spins at most one cell away. At a fixed width it is
bounded by the number of cells. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Stress.Fixed.Construction.Mesh.Root
open Block (region index)
open Recovery.Letter (Sensor)
open scoped Classical InnerProductSpace
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {L R : ℕ} {P : Sensor A 0 L} {κ : ℝ}

theorem index_near {x y : Site} (h : ∀ j, |x j - y j| ≤ 1) (j : Fin 3) :
    index 0 L y j - 1 ≤ index 0 L x j ∧ index 0 L x j ≤ index 0 L y j + 1 := by
  have hw : (0:ℤ) < 2*L+1 := by positivity
  have hi (z : Site) : index 0 L z j = (z j + L)/(2*L+1) := by simp [Block.index,Block.width]
  have h₁ := abs_le.mp (h j)
  have h₂ := Int.ediv_mul_le (y j + L) hw.ne'
  have h₃ := Int.lt_ediv_add_one_mul_self (y j + L) hw
  rw [hi,hi]
  constructor
  · rw [Int.le_ediv_iff_mul_le hw]
    linarith only [h₁.1,h₂,(Int.natCast_nonneg L)]
  · rw [← Int.lt_add_one_iff,Int.ediv_lt_iff_lt_mul hw]
    linarith only [h₁.2,h₃,(Int.natCast_nonneg L)]

/-- The cells of T and their neighbours. -/
@[expose] def around (T : Finset Site) : Set Site := {u | ∃ v ∈ T, ∀ j, v j - 1 ≤ u j ∧ u j ≤ v j + 1}

theorem load_depends (P : Sensor A 0 L) (x : Site → A) (T : Finset Site) :
    DependsOn (load P x T) {z : Site | index 0 L z ∈ around T} := by
  intro σ τ h
  have hin {z : Site} (hz : z ∈ region 0 L T) : index 0 L z ∈ around T :=
    ⟨_,Block.mem_region.mp hz,fun j => ⟨by omega,by omega⟩⟩
  have hf (z : Site) (hz : index 0 L z ∈ around T) (η : Pattern 2 (region 0 L T)) :
      fillRegion (region 0 L T) σ η z = fillRegion (region 0 L T) τ η z := by
    by_cases hi : z ∈ region 0 L T
    · simp only [fillRegion,dite_eq_left hi]
    · simp only [fillRegion,dite_eq_right hi]
      exact h z hz
  unfold load total
  refine congrArg Real.log (integral_congr_ae (.of_forall fun η => ?_))
  refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => P.support i (x i) fun z hz =>
    hf z (hin (Block.tile_subset hi hz)) η) ?_
  rw [weight_fill,weight_fill]
  refine congrArg (fun t => Real.exp (betaChi * t)) (sum_congr rfl fun e he => ?_)
  have hn (j : Fin 3) : |e.1 j - (target e) j| ≤ 1 ∧ |(target e) j - e.1 j| ≤ 1 := by
    have hs : (target e) j - e.1 j = (Pi.single e.2 1 : Site) j := by simp [target]
    have hb : 0 ≤ (Pi.single e.2 1 : Site) j ∧ (Pi.single e.2 1 : Site) j ≤ 1 := by
      by_cases hj : j = e.2
      · subst hj
        simp
      · simp [hj]
    rw [abs_le,abs_le]
    omega
  have hb : index 0 L e.1 ∈ around T ∧ index 0 L (target e) ∈ around T := by
    rcases mem_incident.mp he with hi | hi
    · exact ⟨hin hi,_,Block.mem_region.mp hi,index_near fun j => (hn j).2⟩
    · exact ⟨⟨_,Block.mem_region.mp hi,index_near fun j => (hn j).1⟩,hin hi⟩
  rw [hf _ hb.1]
  exact congrArg (fun z => ⟪_,(z : Spin 2).val⟫_ℝ) (hf _ hb.2 η)

/-- At a fixed width the logarithm grows at most with the number of cells. -/
@[expose] def cost (L : ℕ) (κ : ℝ) : ℝ := |Real.log κ| + betaChi*(6*(box L).card)

theorem cost_nonneg (L : ℕ) (κ : ℝ) : 0 ≤ cost L κ := by
  have := NonGaussian.Threshold.betaChi_pos
  unfold cost
  positivity

theorem load_growth (hκ : 0 < κ) (hP : Floor P κ) (hκ' : κ ≤ 1) (x : Site → A) (T : Finset Site)
    (σ : Ω) : |load P x T σ| ≤ T.card*cost L κ := by
  have h := load_bounds hκ hP hκ' x T σ
  have hl : |load P x T σ - logZ (region 0 L T) σ| ≤ T.card*|Real.log κ| := by
    rw [abs_of_nonpos h.2,abs_of_nonpos (Real.log_nonpos hκ.le hκ')]
    linarith only [h.1]
  have hc : ((incidentBonds (region 0 L T)).card : ℝ) ≤ T.card*(6*(box L).card) := by
    have h₁ := LayerBridge.Strip.incident_le (region 0 L T)
    have h₂ : (region 0 L T).card ≤ T.card*(box L).card :=
      card_biUnion_le_card_mul _ _ _ fun i _ => (card_map _).le
    have h₃ : (incidentBonds (region 0 L T)).card ≤ T.card*(6*(box L).card) := by
      calc
        _ ≤ 6*(T.card*(box L).card) := h₁.trans (Nat.mul_le_mul_left 6 h₂)
        _ = _ := by ring
    exact_mod_cast h₃
  have hz := (logZ_bound (region 0 L T) σ).trans
    (mul_le_mul_of_nonneg_left hc NonGaussian.Threshold.betaChi_pos.le)
  calc
    |load P x T σ| = |(load P x T σ - logZ (region 0 L T) σ) + logZ (region 0 L T) σ| := by
      rw [sub_add_cancel]
    _ ≤ T.card*|Real.log κ| + betaChi*(T.card*(6*(box L).card)) :=
      (abs_add_le _ _).trans (add_le_add hl hz)
    _ = _ := by
      unfold cost
      ring

/-- The corner combination of the cell v with far corner b. -/
theorem local_cut (hκ : 0 < κ) (hP : Floor P κ) (hκ' : κ ≤ 1) {v b : Site}
    (h : ∀ j, -(R:ℤ) ≤ v j ∧ b j ≤ R) : Local R fun x => cut P x v b := by
  have hs (g : Fin 3 → Bool) : cells (v + step g) b ⊆ box R := fun u hu => by
    refine (box_mem_iff _ _).mpr fun j => ?_
    have h₁ := mem_cells.mp hu j
    have h₂ := h j
    rw [Pi.add_apply,step] at h₁
    split_ifs at h₁ <;> omega
  unfold cut corners
  refine Local.sum univ fun g _ => Local.const_mul ⟨fun hw => ?_,fun w => measurable_load P w _,?_⟩ _
  · exact funext fun σ => load_letters P (fun i hi => hw i (hs g hi)) σ
  · exact ⟨_,fun w σ => load_growth hκ hP hκ' w _ σ⟩

theorem cut_depends (P : Sensor A 0 L) (x : Site → A) (v b : Site) : DependsOn (cut P x v b)
    {z : Site | ∀ j, v j - 1 ≤ index 0 L z j ∧ index 0 L z j ≤ b j + 1} := by
  intro σ τ h
  unfold cut corners
  refine sum_congr rfl fun g _ => congrArg (sign g * ·) (load_depends P x _ fun z hz => h z ?_)
  obtain ⟨u,hu,hz⟩ := hz
  intro j
  have h₁ := mem_cells.mp hu j
  have h₂ := hz j
  rw [Pi.add_apply,step] at h₁
  split_ifs at h₁ <;> omega

theorem centered_cut (hκ : 0 < κ) (hP : Floor P κ) (hκ' : κ ≤ 1) {v b : Site}
    (h : ∀ j, -(R:ℤ) ≤ v j ∧ b j ≤ R) : Centered L (R+1) fun x => cut P x v b := by
  refine ⟨(local_cut hκ hP hκ' h).mono (Nat.le_succ R),fun w σ τ hh => ?_⟩
  refine cut_depends P w v b fun z hz => hh z (Block.mem_region.mpr ((box_mem_iff _ _).mpr fun j => ?_))
  have h₁ := h j
  have h₂ := hz j
  push_cast
  omega

theorem cut_letters (P : Sensor A 0 L) {x x' : Site → A} {v b : Site}
    (h : ∀ i ∈ cells v b, x i = x' i) (σ : Ω) : cut P x v b σ = cut P x' v b σ := by
  unfold cut corners
  refine sum_congr rfl fun g _ => congrArg (sign g * ·) (load_letters P (fun i hi => h i ?_) σ)
  refine mem_cells.mpr fun j => ?_
  have h₁ := mem_cells.mp hi j
  rw [Pi.add_apply,step] at h₁
  split_ifs at h₁ <;> omega

theorem cut_growth (hκ : 0 < κ) (hP : Floor P κ) (hκ' : κ ≤ 1) (x : Site → A) {v b : Site} {r : ℕ}
    (h : ∀ j, b j - v j ≤ r) (σ : Ω) : |cut P x v b σ| ≤ 8*(1+(r:ℝ))^3*cost L κ := by
  have hone (g : Fin 3 → Bool) : |sign g * load P x (cells (v + step g) b) σ| ≤
      (1+(r:ℝ))^3*cost L κ := by
    rw [abs_mul,abs_sign,one_mul]
    refine (load_growth hκ hP hκ' x _ σ).trans (mul_le_mul_of_nonneg_right ?_ (cost_nonneg L κ))
    refine slab_card fun j => ?_
    have := h j
    rw [Pi.add_apply,step]
    split_ifs <;> omega
  unfold cut corners
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun g _ => hone g).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
