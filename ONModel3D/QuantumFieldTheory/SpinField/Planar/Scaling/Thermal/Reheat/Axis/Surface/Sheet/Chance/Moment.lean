module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Chance.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Chance.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Power
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The local event estimate passes to a moment above one by a
bounded cover and the chain rule for logarithmic densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi boxSum)
open Equator Equator.Window
open Equator.Prior (point)
open Equator.Prior.Sheet (Thin Covered window blank cube_mono window_neighbors window_subset
  powerCost powerCost_nonneg Tame cube_grid cube_within record_thin)
open Window.Ramp (neighbor_ball)
open Window.Ramp.Budget.Plan.Scale (State)
open Detect.Window.Ramp.Shell (Origin)
open Detect (Coupling Row)

private theorem single_gain (ht : Current.BoundedTwist) (o : Origin) (Q : ℝ) (hQ : 0 ≤ Q) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (β : ℝ) (ν : State) [Coupling β], Row β ν → ∀ {n R : ℕ} {c : Site} {J P T : Finset Site}, 0 < R → (R:ℝ) * Thermal.m β ≤ 1 →
      move c (box (20*R)) ⊆ box n →
      J ⊆ box n → Thin (J ∩ move c (box (2*R+1))) Q → P ⊆ move c (box R) → Disjoint P J →
      T ⊆ box n → Disjoint T (move c (box (2*R))) →
      Tame (sample β n).toMeasure (gain β n J P T) C (order o) := by
  obtain ⟨C,hC,h⟩ := chance ht o Q hQ
  have h₂ := order_le o
  refine ⟨C+2+2,by positivity,?_⟩
  intro β ν _ hrow n R c J P T hR hm hn hj hJ hP hPJ ht hd
  let V := move c (box (2*R))
  let N := move c (box (2*R+1))
  have hN : N ⊆ window c R := cube_mono (by omega)
  have hV : V ⊆ N := cube_mono (by omega)
  have hPV : P ⊆ V := hP.trans (cube_mono (by omega))
  refine gain_reduce (V := V) (N := N) (neighbor_ball c (2*R)) (hN.trans (window_subset hn))
    hPV hd hj ht (by linarith) (order_pos o) ?_
  refine gain_local (U := window c R) (X := boxSum ν R) (window_neighbors hR hn)
    (inter_subset_right.trans hN) (hPV.trans (hV.trans hN)) (sdiff_subset.trans hN) ?_
  exact h β ν hrow PhaseDiagram.XY.aligned hm hR hn (inter_subset_right.trans hN) hJ hP
    (sdiff_subset.trans hN) sdiff_disjoint (hPJ.mono_right inter_subset_left)

/-- Blocks of radius one or two are paid by their crossing bonds. -/
private theorem small_gain {δ : ℝ} (hδ : δ ≤ 1/2) (hδ' : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (β : ℝ) [Coupling β], ∀ {n s : ℕ} {o : Site} {J P T : Finset Site}, 1 ≤ s → s ≤ 2 → move o (box (8*s)) ⊆ box n →
      J ⊆ box n → P ⊆ move o (box s) → Disjoint P J → T ⊆ box n →
      Disjoint T (move o (box (2*s))) → Tame (sample β n).toMeasure (gain β n J P T) C δ := by
  let B := 12 * |betaChi| * (move (0:Site) (box 3)).card + 12
  have hB : 0 ≤ B := by positivity
  refine ⟨B+2+2,by positivity,?_⟩
  intro β _ n s o J P T hs hs' hn hj hP hPJ ht hd
  let V := move o (box s)
  let N := move o (box (s+1))
  have hN : neighborhood N ⊆ box n :=
    (neighbor_ball o (s+1)).trans ((cube_mono (by omega)).trans hn)
  have hV : V ⊆ N := cube_mono (by omega)
  have hE : Disjoint P (N \ V) := disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hy).2 (hP hx)
  refine gain_reduce (V := V) (N := N) (neighbor_ball o s) ((subset_neighborhood N).trans hN) hP
    (hd.mono_right (cube_mono (by omega))) hj ht hδ hδ' ?_
  refine gain_local (U := N) (X := 1) hN inter_subset_right (hP.trans hV) sdiff_subset ?_
  have hν : LayerBridge.Surface.InRegion β N (sample β n) :=
    Detect.Window.Ramp.Budget.Density.in_region _ hN
  have hi : Integrable (Detect.Window.Ramp.Budget.Centered.increment β (sample β n) 1 N (J ∩ N) P (N \ V)
      blank) (Window.Ramp.White.law (sample β n) 1) := by
    have := (negative (X := 1) (Y := blank) (hν _ (Subset.refl _)).window
      (inter_subset_right : J ∩ N ⊆ N) (hP.trans hV) (sdiff_subset : N \ V ⊆ N)
      (empty_subset _) hE).finite.neg
    simpa only [Pi.neg_def,neg_neg] using this
  have hr : Tame (Window.Ramp.White.law (sample β n) 1)
      (Detect.Window.Ramp.Budget.Centered.increment β (sample β n) 1 N (J ∩ N) P (N \ V) blank) B (1/2) := by
    refine ⟨hi,fun e _ => ?_⟩
    refine (chance_crossing (W := N) hν inter_subset_right (hP.trans hV) sdiff_subset
      ((Stress.Fixed.Construction.Displacement.Report.Layer.Ramp.neighbors hP).trans
        (neighbor_ball o s)) (disjoint_union_right.mpr ⟨hPJ.mono_right inter_subset_left,hE⟩)
          e).trans ?_
    rw [Real.sqrt_eq_rpow]
    refine mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ?_) (by positivity)) le_rfl) (by positivity)
    unfold N move
    rw [card_map,card_map]
    exact card_le_card ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ) (by omega))
  exact hr.mono le_rfl hB hδ hδ'

/-- One exponent and one constant for all blocks. -/
private theorem block_gain (ht : Current.BoundedTwist) (o : Origin) (k : ℕ) (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (β : ℝ) (ν : State) [Coupling β], Row β ν → ∀ {n s : ℕ} {a : Site} {J P T : Finset Site}, 1 ≤ s → (s:ℝ) * Thermal.m β ≤ 1 →
      move a (box (8*s)) ⊆ box n →
      J ⊆ box n → Covered k b J → P ⊆ move a (box s) → T ⊆ box n →
      Disjoint T (move a (box (2*s))) → Disjoint P J →
      Tame (sample β n).toMeasure (gain β n J P T) C (order o) := by
  classical
  have h₁ := order_pos o
  have h₂ := order_le o
  obtain ⟨C₁,hC₁,hc₁⟩ := single_gain ht o (40000 * (|b|+1) * k + 450 * 2197) (by positivity)
  obtain ⟨C₂,hC₂,hc₂⟩ := small_gain (δ := order o) (by linarith) h₁
  refine ⟨max (2197*C₁+2) C₂,hC₂.trans (le_max_right _ _),?_⟩
  intro β ν _ hrow n s a J P T hs hm hn hj hJ hP hT hd hPJ
  have hCm : 0 ≤ max (2197*C₁+2) C₂ := hC₂.trans (le_max_right _ _)
  rcases le_or_gt s 2 with h|h
  · exact (hc₂ β hs h hn hj hP hPJ hT hd).mono (le_max_right _ _) hCm le_rfl h₁
  let R := s/3
  have hR : 0 < R := by unfold R; omega
  have h3 : 3*R ≤ s := by unfold R; omega
  obtain ⟨I,hI,hIs,hc⟩ := cube_grid (R := R) (s := s) hR (by unfold R; omega) a
  let K := fun c : Site => move c (box R)
  have hK (c) (hc : c ∈ I) (m : ℕ) (hm : m ≤ 7*s) : move c (box m) ⊆ box n :=
    (cube_within (hIs hc)).trans ((cube_mono (by omega)).trans hn)
  have hK' (c) (hc : c ∈ I) (m : ℕ) (hm : m ≤ s) : Disjoint T (move c (box m)) :=
    hd.mono_right ((cube_within (hIs hc)).trans (cube_mono (by omega)))
  have hf : ∀ E ⊆ I, Tame (sample β n).toMeasure (gain β n J (E.biUnion K) T) (E.card * C₁)
      (order o) := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      intro _
      have he : gain β n J ((∅ : Finset Site).biUnion K) T = fun _ => 0 := by
        funext σ
        rw [biUnion_empty]
        unfold gain
        rw [union_empty]
        ring
      rw [he,card_empty,Nat.cast_zero,zero_mul]
      exact Tame.zero
    | insert c E ha ih =>
      intro hE
      obtain ⟨hcI,hEI⟩ := insert_subset_iff.mp hE
      have hEn : E.biUnion K ⊆ box n :=
        biUnion_subset.mpr fun c hc => hK c (hEI hc) R (by omega)
      have hs := hc₁ β ν hrow (P := K c \ (J ∪ E.biUnion K)) hR
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : R ≤ s))
          (Thermal.m_nonneg (Length.in_band hrow.band))).trans hm) (hK c hcI _ (by omega))
        (union_subset hj hEn) (record_thin hJ E ((card_le_card hEI).trans hI) R _ c)
        sdiff_subset sdiff_disjoint hT (hK' c hcI _ (by omega))
      rw [gain_congr (β := β) (union_sdiff_self_eq_union : J ∪ E.biUnion K ∪ K c \ (J ∪ E.biUnion K) =
        J ∪ E.biUnion K ∪ K c)] at hs
      have he : gain β n J ((insert c E).biUnion K) T =
          fun σ => gain β n J (E.biUnion K) T σ + gain β n (J ∪ E.biUnion K) (K c) T σ := by
        funext σ
        rw [biUnion_insert,union_comm (K c)]
        unfold gain
        rw [← union_assoc]
        ring
      rw [he,card_insert_of_notMem ha]
      have hh := (ih hEI).add hs
      convert hh using 1
      push_cast
      ring
  have hKn : I.biUnion K ⊆ box n := biUnion_subset.mpr fun c hc => hK c hc R (by omega)
  have hKT : Disjoint (I.biUnion K) T :=
    (disjoint_biUnion_left I K T).mpr fun c hc => (hK' c hc R (by omega)).symm
  have hPK : P ⊆ I.biUnion K := hP.trans hc
  have hp : P ⊆ box n := hPK.trans hKn
  have he : gain β n J P T = fun σ => gain β n J (I.biUnion K) T σ +
      -gain β n (J ∪ P) (I.biUnion K) T σ := by
    funext σ
    unfold gain
    rw [show J ∪ P ∪ I.biUnion K = J ∪ I.biUnion K by rw [union_assoc,union_eq_right.mpr hPK]]
    ring
  rw [he]
  refine ((hf I (Subset.refl _)).add (gain_negative (β := β) (union_subset hj hp) hKn hT hKT
    (by linarith) h₁)).mono (le_trans ?_ (le_max_left _ _)) hCm le_rfl h₁
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hI) hC₁) le_rfl

theorem moment (ht : Current.BoundedTwist) : Moment := by
  obtain ⟨o⟩ := Origin.choose ht
  obtain ⟨C,hC,h⟩ := block_gain ht o 2 1
  have h₁ := order_pos o
  have h₂ := order_le o
  refine ⟨1 + order o,powerCost (C+2) (order o),by linarith,
    powerCost_nonneg (by positivity) h₁ (by linarith),?_⟩
  intro β n s a hs hmass hn J P T hj hJ hP hT hd hPJ _
  have hp : P ⊆ box n := hP.trans ((cube_mono (by omega)).trans hn)
  have hPT : Disjoint P T := (hd.mono_right (hP.trans (cube_mono (by omega)))).symm
  have hν := Row.of_band β
  have hm := (h β _ hν hs hmass hn hj hJ hP hT hd hPJ).moment
    (gain_negative (β := β) hj hp hT hPT (by linarith) h₁) (continuous_gain (β := β)).measurable hC zero_le_two h₁
    (by linarith)
  have he : (fun σ => |point (sample β n) J P T σ| ^ (1 + order o)) =ᵐ[(sample β n).toMeasure]
      fun σ => |gain β n J P T σ| ^ (1 + order o) := by
    filter_upwards [Volume.point_eq β hj hp hT hPT] with σ hσ
    rw [hσ,gain_info (β := β) hPT]
  exact ⟨hm.1.congr he.symm,(integral_congr_ae he).trans_le hm.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet
end
