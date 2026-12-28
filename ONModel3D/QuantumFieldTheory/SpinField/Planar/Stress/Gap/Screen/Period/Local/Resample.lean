module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Local.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Regularize
import Mathlib.Tactic.Linarith
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-!
# Resampling inside an embedded chart

Integrating the discarded graph over all external coordinates leaves an
observable on the boundary of the chart. The free-volume Gibbs update
therefore applies even with a remote test in the graph average.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Local


open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory NonGaussian

open Construction Construction.WallGate
open Critical.Cut (box_subset)
open Construction.Displacement (add_mem step_mem)

open Twist
open Construction.Displacement.Report (wall)
open Critical (mem_box_norm)
variable {V E : Type} {u v : E → V} {φ ψ : Site → V} {N M r s : ℕ}
  {x y : Site} {X Y : Observable}

variable [Fintype V] [Fintype E]

section

variable [DecidableEq V]

omit [Fintype V] in
/-- The complement weight involves no edge incident to the strict interior. -/
theorem remainder_agree (h : Chart u v φ s) (hs : 0 < s) (z w : V → Circle)
    (he : ∀ i ∉ (box (s-1)).image φ, z i = w i) :
    graphWeight u v ((fun _ => betaChi) - keep u v φ s) z =
      graphWeight u v ((fun _ => betaChi) - keep u v φ s) w := by
  refine graphWeight_congr _ _ _ (fun e hn => ?_)
  have hnot : ¬ (u e ∈ (box (s-1)).image φ ∨ v e ∈ (box (s-1)).image φ) :=
    fun hi => hn (sub_eq_zero.mpr (ite_eq_left (h.pair_mem hs e hi)).symm)
  exact ⟨he _ (fun hu => hnot (.inl hu)), he _ (fun hv => hnot (.inr hv))⟩

omit [Fintype E] in
/-- Pinning the chart and integrating its complement produces a local wall reading. -/
theorem boundary (h : Chart u v φ s) {G : (V → Circle) → ℝ} (hg : Continuous G)
    (he : ∀ z w, (∀ i ∉ (box (s-1)).image φ, z i = w i) → G z = G w) :
    ∃ B : Observable, Continuous B ∧ DependsOn B (cubeWall s : Set Site) ∧
      read φ B = pinned ((box s).image φ) G := by
  let _ : Nonempty ↥(box s) := ⟨⟨0,origin_mem s⟩⟩
  let p := Function.invFun h.embed
  have hp (a : Site) (ha : a ∈ box s) : (p (φ a)).val = a :=
    congrArg Subtype.val (Function.leftInverse_invFun h.embed.injective ⟨a,ha⟩)
  let F (σ : SpinConfiguration 2) (i : V) := XY.point (σ (p i).val)
  have hf : Continuous F :=
    continuous_pi fun i => XY.point.continuous.comp (continuous_apply (p i).val)
  refine ⟨fun σ => pinned ((box s).image φ) G (F σ),
    (continuous_pinned _ hg).comp hf, ?_, ?_⟩
  · intro σ τ hστ
    change pinned ((box s).image φ) G (F σ) = pinned ((box s).image φ) G (F τ)
    unfold pinned
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    refine he _ _ ?_
    intro i hi
    by_cases hm : i ∈ (box s).image φ
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
      have hw : a ∈ cubeWall s := Finset.mem_sdiff.mpr
        ⟨ha, fun ha' => hi (Finset.mem_image.mpr ⟨a,ha',rfl⟩)⟩
      have hm : φ a ∈ (box s).image φ := Finset.mem_image.mpr ⟨a,ha,rfl⟩
      simp only [fixAngles, ite_eq_left hm]
      have hw' : (p (φ a)).val ∈ cubeWall s := (hp a ha).symm ▸ hw
      exact congrArg XY.point (hστ _ hw')
    · simp only [fixAngles, ite_eq_right hm]
  · funext z
    change pinned _ G (F (fun x => XY.point.symm (z (φ x)))) = _
    refine pinned_congr _ _ fun i hi => ?_
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    simp only [F, hp a ha, Homeomorph.apply_symm_apply]

/-- The discarded edges and a remote test have a common boundary density. -/
theorem reweight (h : Chart u v φ s) (hs : 0 < s)
    {G : (V → Circle) → ℝ} (hg : Continuous G)
    (he : ∀ z w, (∀ i ∉ (box (s-1)).image φ, z i = w i) → G z = G w) :
    ∃ B : Observable, Continuous B ∧ DependsOn B (cubeWall s : Set Site) ∧
      ∀ X : Observable, Continuous X → DependsOn X (box s : Set Site) →
        (∫ z, read φ X z * G z * graphWeight u v (fun _ => betaChi) z ∂XY.product V) =
          (∫ σ, X σ * B σ ∂(Gap.Report.freeLaw (box s)).toMeasure) *
            ∫ z, graphWeight u v (keep u v φ s) z ∂XY.product V := by
  let W := graphWeight u v (keep u v φ s)
  let U := graphWeight u v ((fun _ => betaChi) - keep u v φ s)
  have hw : Continuous W := continuous_graphWeight _ _ _
  have hu : Continuous U := continuous_graphWeight _ _ _
  have hsplit (z) : W z * U z = graphWeight u v (fun _ => betaChi) z := by
    unfold W U
    rw [← graphWeight_add, add_sub_cancel]
  obtain ⟨B,hb,hB,hpin⟩ := boundary h (hg.fun_mul hu) (fun z w eq =>
    congrArg₂ (· * ·) (he z w eq) (remainder_agree h hs z w eq))
  refine ⟨B,hb,hB,fun F hc hl => ?_⟩
  have hprod : DependsOn (fun σ => F σ * B σ) (box s : Set Site) :=
    fun _ _ eq => congrArg₂ (· * ·) (hl eq) (hB fun x hx => eq x (Finset.mem_sdiff.mp hx).1)
  have ha := h.average (hc.fun_mul hb) hprod
  change (∫ z, read φ (fun σ => F σ * B σ) z * W z ∂XY.product V) /
      (∫ z, W z ∂XY.product V) = _ at ha
  have hd : 0 < ∫ z, W z ∂XY.product V := total_pos hw (graphWeight_pos _ _ _)
  have hf := integral_pinned ((box s).image φ) (hg.fun_mul hu) ((continuous_read φ hc).fun_mul hw)
    (fun z w eq => congrArg₂ (· * ·)
      (read_agree hl z w fun a ha => eq _ (Finset.mem_image.mpr ⟨a,ha,rfl⟩))
      (Chart.graph_agree z w eq))
  refine Eq.trans ?_ ((div_eq_iff hd.ne').mp ha)
  refine Eq.trans ?_ (hf.symm.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [← hsplit z, mul_mul_mul_comm]
  · rw [← hpin]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change read φ F z * W z * read φ B z = read φ F z * read φ B z * W z
    exact mul_right_comm _ _ _

theorem resample (h : Chart u v φ s) (hs : 0 < s)
    (hc : Continuous X) (hl : DependsOn X (box (s-1) : Set Site))
    {G : (V → Circle) → ℝ} (hg : Continuous G)
    (he : ∀ z w, (∀ i ∉ (box (s-1)).image φ, z i = w i) → G z = G w) :
    Twist.average (graphWeight u v (fun _ => betaChi)) (fun z => read φ X z * G z) =
      Twist.average (graphWeight u v (fun _ => betaChi)) (fun z => read φ (wall s X) z * G z) := by
  obtain ⟨B,hB,hb,ha⟩ := reweight h hs hg he
  have hm : DependsOn X (box s : Set Site) :=
    hl.mono (Finset.coe_subset.mpr (box_subset (Nat.sub_le s 1)))
  have hw : Continuous (wall s X) := Shell.continuous_gibbsAverage (.of_continuous hc) hl
  have hl' := Displacement.Report.support hc.measurable hs hm
  have hn : neighborhood (box (s-1)) ⊆ box s :=
    (Critical.Activation.neighborhood_box _).trans (box_subset (by omega))
  have ho : DependsOn B (↑(box (s-1)) : Set Site)ᶜ :=
    hb.mono (fun _ hx => (Finset.mem_sdiff.mp hx).2)
  have hup := Gap.Report.integral_free_update hn (IsBoundedObservable.of_continuous hc)
    (.of_continuous hB) ho
  unfold Twist.average
  rw [ha X hc hm,ha (wall s X) hw hl']
  exact congrArg (fun a => a * _ / _) hup

end

private theorem separated {b c : Site} (hd : 16*(s:ℝ) < dist x y)
    (hb : b ∈ box (4*s)) (hc : c ∈ box (4*s)) (e : y+c = x+b) : False := by
  have hsub : x-y = c-b := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm c y, e]
  rw [dist_eq_norm, hsub] at hd
  have hle := (norm_sub_le c b).trans (add_le_add (mem_box_norm.mp hc) (mem_box_norm.mp hb))
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hle
  linarith only [hd, hle, Nat.cast_nonneg (α := ℝ) s]

omit [Fintype V] [Fintype E] in
private theorem Chart.inject_shift (h : Chart u v φ N)
    (hr : r+4*s ≤ N) (hx : x ∈ box r) (hy : y ∈ box r)
    {b c : Site} (hb : b ∈ box (4*s)) (hc : c ∈ box (4*s))
    (he : φ (y+c) = φ (x+b)) : y+c = x+b := by
  have hm : r + 4*s ≤ N+1 := by omega
  have hc' : y+c ∈ box (N+1) := box_subset hm (add_mem hy hc)
  have hb' : x+b ∈ box (N+1) := box_subset hm (add_mem hx hb)
  exact h.inj hc' hb' he

omit [Fintype V] [Fintype E] in
theorem Chart.disjoint [DecidableEq V] (h : Chart u v φ N)
    (hr : r+4*s ≤ N) (hx : x ∈ box r) (hy : y ∈ box r) (hd : 16*(s:ℝ) < dist x y) :
    Disjoint ((box (4*s)).image fun z => φ (x+z)) ((box (4*s)).image fun z => φ (y+z)) := by
  refine Finset.disjoint_left.mpr fun a h₁ h₂ => ?_
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨c,hc,he⟩ := Finset.mem_image.mp h₂
  exact separated hd hb hc (h.inject_shift hr hx hy hb hc he)

omit [Fintype V] in
theorem remote [DecidableEq V]
    (hd : Disjoint ((box (4*s)).image φ) ((box (4*s)).image ψ))
    (hy : DependsOn Y (box s : Set Site)) (z w : V → Circle)
    (he : ∀ i ∉ (box (s-1)).image φ, z i = w i) :
    read ψ Y z = read ψ Y w := by
  refine read_agree hy z w fun a ha => he _ fun hm => ?_
  exact Finset.disjoint_left.mp hd
    (Finset.image_mono φ (box_subset (by omega : s-1 ≤ 4*s)) hm)
    (Finset.mem_image.mpr ⟨a,box_subset (by omega : s ≤ 4*s) ha,rfl⟩)

theorem walls [DecidableEq V] (h : Chart u v φ (4*s)) (h' : Chart u v ψ (4*s))
    (hs : 0 < s)
    (hi : Disjoint ((box (4*s)).image φ) ((box (4*s)).image ψ))
    (hcX : Continuous X) (hcY : Continuous Y)
    (hX : DependsOn X (box (s-1) : Set Site)) (hY : DependsOn Y (box (s-1) : Set Site)) :
    Twist.average (graphWeight u v (fun _ => betaChi))
        (fun z => read φ X z * read ψ Y z) =
      Twist.average (graphWeight u v (fun _ => betaChi))
        (fun z => read φ (wall s X) z * read ψ (wall s Y) z) := by
  have hm : s ≤ 4*s := by omega
  have hs' : box (s-1) ⊆ box s := box_subset (Nat.sub_le s 1)
  have hy := hY.mono (Finset.coe_subset.mpr hs')
  have hw := Displacement.Report.support hcX.measurable hs
    (hX.mono (Finset.coe_subset.mpr hs'))
  have hc : Continuous (wall s X) := Shell.continuous_gibbsAverage (.of_continuous hcX) hX
  rw [resample (h.mono hm) hs hcX hX (continuous_read ψ hcY) (remote hi hy)]
  simp_rw [mul_comm (read φ (wall s X) _)]
  exact resample (h'.mono hm) hs hcY hY (continuous_read φ hc) (remote hi.symm hw)

theorem Chart.walls (h : Chart u v φ N) (hs : 0 < s)
    (hr : r+4*s ≤ N) (hx : x ∈ box r) (hy : y ∈ box r) (hd : 16*(s:ℝ) < dist x y)
    (hcX : Continuous X) (hcY : Continuous Y)
    (hX : DependsOn X (box (s-1) : Set Site)) (hY : DependsOn Y (box (s-1) : Set Site)) :
    Twist.average (graphWeight u v (fun _ => betaChi))
        (read φ (fun σ => X (StatisticalMechanics.shift x σ) * Y (StatisticalMechanics.shift y σ))) =
      Twist.average (graphWeight u v (fun _ => betaChi))
        (read φ (fun σ => wall s X (StatisticalMechanics.shift x σ) *
          wall s Y (StatisticalMechanics.shift y σ))) := by
  classical
  have hi := h.disjoint hr hx hy hd
  exact Local.walls (h.shift hx hr) (h.shift hy hr) hs hi hcX hcY hX hY


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Local
end
