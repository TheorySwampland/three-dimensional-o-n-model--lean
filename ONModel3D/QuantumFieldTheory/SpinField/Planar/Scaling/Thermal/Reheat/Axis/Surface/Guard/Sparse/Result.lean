module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Sparse.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Sparse.Annulus
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Blocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A dense record forces the safe annulus away from the plane.
Split this annulus by height and sum the conditional information
over the cells meeting the bounded set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Equator.Arm.Opening.Guard (Flat missing)

open Equator.Arm.Opening.Guard (mem_cube mem_box meets shadow shadow_sub missing_mono missing_anti
  cell cells cell_mem cell_near)
open Detect.Displacement.Report (Layer.marginalEntropy)
open scoped Classical

private theorem cube_dense (hblock : Sheet.Block) (hc₀₀ : Corner) (ha : Across) (hr₀ : Relay)
    (hU₀ : Sheet.Screen.Uniform)
    (K : ℝ) {s ε : ℝ} (hs : 0 < s)
    (hε : 0 < ε) : ∃ (η : ℝ) (N : ℕ), 0 < η ∧ Eventual fun β r => ∀ (o : Site) (J U V : Finset Site),
      ‖o‖ ≤ K*r → Flat J → Flat U → ((missing J 0 ⌈N*r⌉₊).card : ℝ) ≤ η * r^2 →
      (∀ x ∈ U, ‖x - o‖ ≤ s/8*r) → (∀ y ∈ V, s*r ≤ ‖y - o‖) → information β J U V ≤ ε := by
  have he : 0 < ε/4 := by positivity
  obtain ⟨c₀,hc₀,hrel⟩ := relay_cost hr₀ he
  let c := min c₀ 1
  have hc : 0 < c := lt_min hc₀ one_pos
  have hc₁ : c ≤ 1 := min_le_right ..
  let h := c*s/16
  have hh : 0 < h := by unfold h; positivity
  let K' := |K| + s + 2
  obtain ⟨η₁,N₁,hη₁,δ,hδ,h₁⟩ := side hblock hc₀₀ ha hU₀ K' hh he
  obtain ⟨η₂,N₂,_,θ,hθ,h₂⟩ := opposite hU₀ ha K' hh he
  let N := max N₁ (max N₂ ⌈K'+s+1⌉₊)
  refine ⟨min η₁ (h^2/2),N,by positivity,min δ (min θ (1/(s/8+1))),by positivity,?_⟩
  have hn : Tendsto (fun r : ℝ => ⌈s/8*r⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  filter_upwards [hn.eventually hrel,h₁,h₂,eventually_ge_atTop (1:ℝ),
    (tendsto_id.const_mul_atTop hs).eventually_ge_atTop 8] with r hr h₁ h₂ hr₁ hr₈
  intro β hmass o J U V ho hJ hU hj hu hv
  have h₀ : 0 < r := zero_lt_one.trans_le hr₁
  have hr₈' : 8 ≤ s*r := hr₈
  let q := ⌈s/8*r⌉₊
  have hq : s/8*r ≤ q := Nat.le_ceil _
  have hq' : (q:ℝ) ≤ s/8*r + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  specialize h₁ β (le_min_iff.mp hmass).1
  specialize h₂ β (le_min_iff.mp (le_min_iff.mp hmass).2).1
  have hm : (q:ℝ)*Thermal.m β ≤ 1 := by
    have ht := hq'.trans (show s/8*r+1 ≤ (s/8+1)*r by linarith only [hr₁])
    refine (mul_le_mul_of_nonneg_right ht (m_nonneg (Length.in_band β.property))).trans ?_
    rw [mul_assoc,mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < s/8+1)).mp (le_min_iff.mp (le_min_iff.mp hmass).2).2
  let E := safe o J q c₀
  have hsup {x : Site} (hx : x ∈ E) : ‖x - o‖ ≤ 2*q ∧ q < ‖x - o‖ := by
    obtain ⟨g₁,g₂⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1
    have g₃ := mem_cube.mp g₁
    push_cast at g₃
    exact ⟨g₃,not_le.mp fun g => g₂ (mem_cube.mpr g)⟩
  have hK : K*r ≤ |K| * r := mul_le_mul_of_nonneg_right (le_abs_self K) h₀.le
  have hbound {x : Site} (hx : x ∈ E) : ‖x‖ ≤ K'*r := by
    have g := norm_sub_norm_le x o
    have : 0 ≤ s*r := by positivity
    unfold K'
    linarith only [g,(hsup hx).1,hq',ho,hK,this,hr₁]
  have hNr {M : ℕ} (hM : M ≤ N) : ⌈(M:ℝ)*r⌉₊ ≤ ⌈(N:ℝ)*r⌉₊ :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hM) h₀.le)
  have hheight {x : Site} (hx : x ∈ E) : h*r ≤ |(x 0 : ℝ)| := by
    let p := ⌊c/2*q⌋₊
    have hp : (p:ℝ) ≤ c/2*q := Nat.floor_le (by positivity)
    have hp' : h*r ≤ (p:ℝ)+1 := by
      have g₁ := (Nat.lt_floor_add_one (c/2*q)).le
      have g₂ := mul_le_mul_of_nonneg_left hq (show 0 ≤ c/2 by positivity)
      have g₃ : h*r = c/2*(s/8*r) := by unfold h; ring
      rw [g₃]
      exact g₂.trans g₁
    have hhr : 0 < h*r := by positivity
    have hcount : ((missing J 0 ⌈(N:ℝ)*r⌉₊).card : ℝ) < ((p:ℝ)+1)^2 := by
      have g₁ := pow_le_pow_left₀ hhr.le hp' 2
      have g₂ := mul_le_mul_of_nonneg_right (min_le_right η₁ (h^2/2)) (sq_nonneg r)
      have g₃ : 0 < h^2*r^2 := by positivity
      rw [mul_pow] at g₁
      linarith only [hj,g₁,g₂,g₃]
    have hroom : ‖x‖ + p ≤ (⌈(N:ℝ)*r⌉₊ : ℝ) := by
      have g₁ : K'+s+1 ≤ N := (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((le_max_right N₂ _).trans (le_max_right N₁ _)))
      have g₂ := (mul_le_mul_of_nonneg_right g₁ h₀.le).trans (Nat.le_ceil _)
      have g₃ := mul_le_mul_of_nonneg_right hc₁ (Nat.cast_nonneg (α := ℝ) q)
      have : 0 ≤ s*r := by positivity
      linarith only [hbound hx,hp,g₂,g₃,hq',this,hr₁]
    obtain ⟨y,hy,hxy⟩ := meets hcount hroom
    have g₁ := (Finset.mem_filter.mp hx).2 y hy
    have g₂ := norm_sub_le_norm_sub_add_norm_sub x (shadow x) y
    have g₃ := shadow_sub x
    have g₄ := mul_le_mul_of_nonneg_right (min_le_left c₀ 1) (Nat.cast_nonneg (α := ℝ) q)
    change c*q ≤ c₀*q at g₄
    have g₅ := mul_le_mul_of_nonneg_left hq (show 0 ≤ c/2 by positivity)
    have g₆ : h*r = c/2*(s/8*r) := by unfold h; ring
    rw [g₆]
    linarith only [g₁,g₂,g₃,g₄,g₅,hxy,hp]
  let A := E.filter fun x => (0:ℝ) < x 0
  let B := E.filter fun x => ¬ (0:ℝ) < x 0
  have hAB : A ∪ B = E := Finset.filter_union_filter_not_eq _ _
  have hA : ∀ x ∈ A, ‖x‖ ≤ K'*r ∧ h*r ≤ x 0 := fun x hx => by
    obtain ⟨g₁,g₂⟩ := Finset.mem_filter.mp hx
    exact ⟨hbound g₁,(hheight g₁).trans_eq (abs_of_pos g₂)⟩
  have hB : ∀ x ∈ B, ‖x‖ ≤ K'*r ∧ (x 0:ℝ) ≤ -(h*r) := fun x hx => by
    obtain ⟨g₁,g₂⟩ := Finset.mem_filter.mp hx
    have g₃ := hheight g₁
    rw [abs_of_nonpos (not_lt.mp g₂)] at g₃
    exact ⟨hbound g₁,by linarith only [g₃]⟩
  let F := J ∪ U ∪ (box ⌈(N:ℝ)*r⌉₊).filter fun x => x 0 = 0
  have hF : Flat F := fun x hx => by
    rcases Finset.mem_union.mp hx with hx|hx
    · exact (Finset.mem_union.mp hx).elim (hJ x) (hU x)
    exact (Finset.mem_filter.mp hx).2
  have hF₀ : missing F 0 ⌈(N:ℝ)*r⌉₊ = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨g₁,g₂,g₃⟩ := Finset.mem_filter.mp hx
    have g₄ := mem_cube.mp g₁
    rw [sub_zero] at g₄
    exact g₃ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_box.mpr g₄,g₂⟩))
  have card {M : ℕ} {η' : ℝ} {E : Finset Site} (hM : M ≤ N)
      (hE : ((missing E 0 ⌈(N:ℝ)*r⌉₊).card : ℝ) ≤ η' * r^2) :
      ((missing E 0 ⌈(M:ℝ)*r⌉₊).card : ℝ) ≤ η' * r^2 :=
    (Nat.cast_le.mpr (Finset.card_le_card (missing_mono (hNr hM)))).trans hE
  have hj₁ : ((missing J 0 ⌈(N₁:ℝ)*r⌉₊).card : ℝ) ≤ η₁ * r^2 := card (le_max_left _ _)
    (hj.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg r)))
  have hhr : 0 < h*r := by positivity
  have k₁ : information β J A F ≤ ε/4 := h₁ 1 (Or.inl rfl) J F A hJ hF hj₁
    (by simpa only [Int.cast_one,one_mul] using hA)
  have k₂ : information β J B F ≤ ε/4 := h₁ (-1) (Or.inr rfl) J F B hJ hF hj₁ fun x hx => by
    simp only [Int.cast_neg,Int.cast_one,neg_one_mul]
    exact ⟨(hB x hx).1,by linarith only [(hB x hx).2]⟩
  have k₃ : information β F A B ≤ ε/4 := by
    refine h₂ F A B hF ?_ hA hB
    refine card ((le_max_left _ _).trans (le_max_right _ _)) ?_
    rw [hF₀,Finset.card_empty,Nat.cast_zero]
    positivity
  have k₄ := halves β (Finset.subset_union_left.trans Finset.subset_union_left)
    (Finset.subset_union_right.trans Finset.subset_union_left) hF
    (fun x hx => (Finset.mem_filter.mp hx).2) (fun x hx => by linarith only [(hB x hx).2,hhr]) k₁ k₂ k₃
  rw [hAB] at k₄
  have g := hr β hm o J U V hJ (fun x hx => mem_cube.mpr ((hu x hx).trans hq))
    (Finset.disjoint_left.mpr fun y hy hz => by
      have g₁ := mem_cube.mp hz
      push_cast at g₁
      linarith only [g₁,hv y hy,hq',hr₈'])
  exact g.trans ((add_le_add k₄ (le_refl (ε/4))).trans_eq (by ring))

theorem dense (hblock : Sheet.Block) (hc₀₀ : Corner) (ha : Across) (hr₀ : Relay)
    (hU₀ : Sheet.Screen.Uniform) : Dense := by
  intro K s ε hs hε
  let M := ⌈K/(s/8)⌉₊
  let m : ℝ := (cells M).card + 1
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨η,N,hη,δ,hδ,h⟩ := cube_dense hblock hc₀₀ ha hr₀ hU₀ K hs (show 0 < ε/m by positivity)
  refine ⟨η,N,hη,δ,hδ,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with r hr h₀
  intro β hm₀ J U V hJ hU hj hu hv
  specialize hr β hm₀
  have hl : 0 < s/8*r := by positivity
  rw [← cmi_fresh,cmi_eq]
  refine (Equator.Prior.Square.blocks (Layer.marginalEntropy β (XY.freeState β)) J (U \ J) (V \ J) (cells M)
    (cell (s/8*r)) (show 0 ≤ ε/m by positivity) Finset.sdiff_disjoint
    (fun x hx => cell_mem hl ?_) fun q hq I hi hi' _ hn => ?_).trans ?_
  · refine (hu x (Finset.mem_sdiff.mp hx).1).trans ?_
    have h₁ : K ≤ M*(s/8) := (div_le_iff₀ (show 0 < s/8 by positivity)).mp (Nat.le_ceil _)
    linarith only [mul_le_mul_of_nonneg_right h₁ h₀.le]
  · obtain ⟨o,ho⟩ := hn
    have mem {x : Site} (hx : x ∈ (U \ J).filter (cell (s/8*r) · = q)) : x ∈ U :=
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
    rw [← cmi_eq]
    refine hr o I _ _ (hu o (mem ho)) (fun x hx => ?_) (fun x hx => hU x (mem hx))
      ((Nat.cast_le.mpr (Finset.card_le_card (missing_anti hi))).trans hj) (fun x hx => ?_)
      fun y hy => ?_
    · exact (Finset.mem_union.mp (hi' hx)).elim (hJ x) fun hx => hU x (Finset.mem_sdiff.mp hx).1
    · exact cell_near hl ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp ho).2.symm)
    rw [norm_sub_rev]
    exact hv o (mem ho) y (Finset.mem_sdiff.mp hy).1
  rw [← mul_div_assoc,div_le_iff₀ hm,mul_comm]
  exact mul_le_mul_of_nonneg_left (by unfold m; linarith only) hε.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard
end
