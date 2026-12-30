module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Grid
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reveal the grid in a fixed order. The conditioning record only
increases, and each increment is bounded by a seam or a corner cost
uniformly along the varying temperatures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Finset
open Planar.Recovery (location)
open Equator.Arm.Opening.Guard (Flat)
open Planar.Stress.Fixed.Gap.Report (Test)

namespace Slit

private theorem sum_pieces {β : Band} {I : Type*} [DecidableEq I]
    (s : Finset I) (A : I → Finset Site) (J K : Finset Site) (δ : ℝ)
    (hA : ∀ j ∈ s, Flat (A j))
    (h : ∀ j ∈ s, ∀ R : Finset Site, J ⊆ R → Flat R → Guard.information β R K (A j) ≤ δ)
    (R : Finset Site) (hJR : J ⊆ R) (hR : Flat R) :
    Guard.information β R K (s.biUnion A) ≤ (s.card:ℝ)*δ := by
  induction s using Finset.induction generalizing R with
  | empty => simp [Guard.information,Detect.Displacement.Report.Layer.cmi]
  | insert j s hj ih =>
    rw [Finset.biUnion_insert,Seam.add_record,Finset.card_insert_of_notMem hj,Nat.cast_succ,
      add_mul,one_mul,add_comm ((s.card:ℝ)*δ)]
    have hj' := Finset.mem_insert_self j s
    exact add_le_add (h j hj' R hJR hR)
      (ih (fun k hk => hA k (Finset.mem_insert_of_mem hk))
        (fun k hk => h k (Finset.mem_insert_of_mem hk)) (R ∪ A j) (hJR.trans subset_union_left)
        (fun x hx => (Finset.mem_union.mp hx).elim (hR x) (hA j hj' x)))

theorem gap {B₀ : ℕ → Band} {a : ℕ → Spacing}
    (hc : Guard.Corner) (hsl : Guard.Slit) (ha : Vanishing a)
    (hmass : Tendsto (fun i => (a i).val⁻¹ * Thermal.m (B₀ i)) atTop (𝓝 0))
    {I H : Type*} [Fintype I] [Fintype H] {M s ε : ℝ}
    (hM : 0 ≤ M) (hs : 0 < s) (hε : 0 < ε) :
    ∃ d₀ > (0:ℝ), ∀ d ∈ Set.Ioo 0 d₀, ∃ b > (0:ℝ), ∀ᶠ i in atTop,
      ∀ (J K P : Finset Site) (A : I → Finset Site) (B : H → Finset Site),
        Flat J → Flat P → P = univ.biUnion A ∪ univ.biUnion B →
        (∀ x ∈ P, ∀ y ∈ K, s ≤ (a i).val*‖x-y‖) →
        (∀ j, ∃ (q : Fin 2) (c : ℝ),
          (∀ x ∈ A j, |location (a i) x q.succ-c| ≤ b ∧ ∀ k : Fin 2, |location (a i) x k.succ| ≤ M) ∧
          (∀ x : Site, x 0 = 0 → ∀ y ∈ A j, (a i).val*‖x-y‖ ≤ d →
            x ∈ J ∨ |location (a i) x q.succ-c| ≤ b)) →
        (∀ j, ∀ x ∈ B j, ∀ y ∈ B j, (a i).val*‖x-y‖ ≤ 8*d) →
        ∀ F : SpinConfiguration 2 → ℝ, Test F 1 → DependsOn F (K : Set Site) →
          Recovery.Plane.Seam.gap (XY.freeState (B₀ i)) J (P : Set Site) F ≤ ε := by
  classical
  let C : ℝ := (Fintype.card I : ℝ) + (Fintype.card H : ℝ) + 1
  let δ := ε/(2*C)
  have hC : 0 < C := by unfold C; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨q,hq,hend⟩ := Seam.endpoint_cost hc ha hmass hs hδ
  let d₀ := min s (q/8)
  have hd₀ : 0 < d₀ := by unfold d₀; positivity
  refine ⟨d₀,hd₀,fun d hd => ?_⟩
  have hds : d ≤ s := hd.2.le.trans (min_le_left _ _)
  have hdq : 8*d ≤ q := by
    have h := hd.2.le.trans (min_le_right s (q/8))
    linarith only [h]
  obtain ⟨b,hb,haxis⟩ := Seam.axis hsl ha hmass hM hd.1 hδ
  refine ⟨b,hb,?_⟩
  filter_upwards [haxis,hend] with i hi he J K P A B hJ hP hp hsep hA hB F hF hdep
  let S : Finset Site := univ.biUnion A
  let T : Finset Site := univ.biUnion B
  have hSA (j : I) : A j ⊆ S := fun x hx => mem_biUnion.mpr ⟨j,mem_univ j,hx⟩
  have hTB (j : H) : B j ⊆ T := fun x hx => mem_biUnion.mpr ⟨j,mem_univ j,hx⟩
  have hSP : S ⊆ P := hp.symm ▸ subset_union_left
  have hTP : T ⊆ P := hp.symm ▸ subset_union_right
  have hSA' (j : I) : A j ⊆ P := (hSA j).trans hSP
  have hTB' (j : H) : B j ⊆ P := (hTB j).trans hTP
  have hS : Guard.information (B₀ i) J K S ≤ (Fintype.card I : ℝ)*δ := by
    refine sum_pieces univ A J K δ (fun j _ x hx => hP x (hSA' j hx)) ?_ J le_rfl hJ
    intro j _ R hJR hR
    obtain ⟨k,c,hbox,hnear⟩ := hA j
    exact hi k R K (A j) c hR (fun x hx => hP x (hSA' j hx))
      (fun x hx => ⟨(hbox x hx).1,(hbox x hx).2 (1-k)⟩)
      (fun x hzero y hy hxy => (hnear x hzero y hy hxy).imp (fun hx => hJR hx) id)
      (fun x hx y hy => hds.trans (hsep x (hSA' j hx) y hy))
  have hT : Guard.information (B₀ i) (J ∪ S) K T ≤ (Fintype.card H : ℝ)*δ := by
    refine sum_pieces univ B J K δ (fun j _ x hx => hP x (hTB' j hx)) ?_ (J ∪ S) subset_union_left ?_
    · intro j _ R _ hR
      rcases (B j).eq_empty_or_nonempty with hb'|⟨o,ho⟩
      · rw [hb']
        have hzero : Guard.information (B₀ i) R K ∅ = 0 := by simp [Guard.information,Detect.Displacement.Report.Layer.cmi]
        rw [hzero]
        exact hδ.le
      exact he R K (B j) o hR (fun x hx => (hB j x hx o ho).trans hdq)
        (fun y hy => by rw [norm_sub_rev y o]; exact hsep o (hTB' j ho) y hy)
    · exact fun x hx => (mem_union.mp hx).elim (hJ x) (fun hx => hP x (hSP hx))
  have hcost : Guard.information (B₀ i) J K P ≤ ε/2 := by
    rw [hp,Seam.add_record]
    have hsum : 2*C*δ = ε := by unfold δ; field_simp
    dsimp only [C] at hsum
    nlinarith only [hS,hT,hsum,hδ]
  refine Seam.gap_of_cost (B₀ i) ?_ hF hdep hcost
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have h := hsep x hy x hx
  rw [sub_self,norm_zero,mul_zero] at h
  exact hs.not_ge h

end Slit

namespace Grid

open Planar.Recovery.Plane Planar.Recovery.Plane.Footprint.Exterior.Grid
open Set

variable {D : Set ℂ}

theorem gap {B₀ : ℕ → Band} {a : ℕ → Spacing}
    (hc : Guard.Corner) (hsl : Guard.Slit) (ha : Vanishing a)
    (hmass : Tendsto (fun i => (a i).val⁻¹ * Thermal.m (B₀ i)) atTop (𝓝 0))
    (hD : Bornology.IsBounded D) (g : Cover D) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop, ∀ K : Finset Site,
      (∀ y ∈ K, s ≤ (a i).val*(y 0:ℝ)) →
      ∀ F : SpinConfiguration 2 → ℝ, Test F 1 → DependsOn F (K : Set Site) →
      (∫ σ, ((XY.freeState (B₀ i)).toMeasure[F | Planar.Recovery.Cell.information (sites (a i) (patch g w) ∪ sites (a i) D)] σ -
        (XY.freeState (B₀ i)).toMeasure[F | Planar.Recovery.Cell.information (sites (a i) (patch g w))] σ)^2 ∂(XY.freeState (B₀ i)).toMeasure) ≤ ε := by
  classical
  obtain ⟨C,hC⟩ := hD.exists_norm_le
  let M := max 0 C
  have hM : ∀ z ∈ D, ‖z‖ ≤ M := fun z hz => (hC z hz).trans (le_max_right _ _)
  obtain ⟨d₀,hd₀,h⟩ := Slit.gap hc hsl ha hmass (I := Line g) (H := Corner g)
    (le_max_left 0 C) hs hε
  let d := min d₀ g.side / 8
  have hd : 0 < d := div_pos (lt_min hd₀ g.side_pos) (by norm_num)
  have hd₁ : d < d₀ := by
    dsimp only [d]
    linarith only [min_le_left d₀ g.side,hd₀]
  have hd₂ : 4*d < g.side := by
    dsimp only [d]
    linarith only [min_le_right d₀ g.side,g.side_pos]
  obtain ⟨b,hb,hgap⟩ := h d ⟨hd,hd₁⟩
  have ht : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hw₀ : ∀ᶠ w : ℝ in 𝓝[>] 0, 0 < w := self_mem_nhdsWithin
  filter_upwards [hw₀,ht.eventually_le_const hd,ht.eventually_le_const hb] with w hw hwd hwb
  filter_upwards [hgap] with i hi
  intro K hK F hF hdep
  let J := retained (a i) g w
  let P := missing (a i) g w hD
  have hsep (x : Site) (hx : x ∈ P) (y : Site) (hy : y ∈ K) : s ≤ (a i).val*‖x-y‖ := by
    have hx₀ := flat_missing (a i) g w hD x hx
    have hz : location (a i) x 0 = 0 := by simp [location,hx₀]
    have hpos : 0 ≤ location (a i) y 0 := hs.le.trans (hK y hy)
    calc
      s ≤ location (a i) y 0 := hK y hy
      _ = |location (a i) x 0-location (a i) y 0| := by
        rw [hz,zero_sub,abs_neg,abs_of_nonneg hpos]
      _ ≤ _ := Planar.Recovery.Plane.Footprint.Exterior.Grid.site_distance 0
  have h := hi J K P (lineRecord (a i) g w d hD) (cornerRecord (a i) g w d hD)
    (flat_retained (a i) g w) (flat_missing (a i) g w hD)
    (record_split (a i) g hD (by linarith only [hwd,hd])) hsep
    (line_geometry hM hw.le hwd hwb hd₂) (fun j x hx y hy => corner_diameter hd.le hx hy)
    F hF hdep
  have hJ : (J : Set Site) = sites (a i) (patch g w) := Set.ext fun _ => mem_retained
  have hP : (P : Set Site) = sites (a i) D \ sites (a i) (patch g w) :=
    Set.ext fun _ => mem_missing
  rw [Recovery.Plane.Seam.gap,hJ,hP,Set.union_sdiff_self] at h
  exact h

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior
end
