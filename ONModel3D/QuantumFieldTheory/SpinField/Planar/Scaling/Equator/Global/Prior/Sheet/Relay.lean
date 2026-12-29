module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Count
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! One panel between two cubes separates them up to a small error
after reading part of several Lipschitz sheets. It has bounded precision
and stays at a positive fraction of the scale from the exact record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open Filter MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (boxSum_pos)
open Window
open Window.Bridge (in_cube in_ball)
open Window.Ramp (Panel truth ball Gap Ready Rate ratio choose_ratio neighbor_ball)
open Window.Ramp.Shell (Origin)
open Window.Ramp.Budget (raise)
open Stress.Fixed.Construction.Displacement.Report

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

local notation "mi" => UniqueCFT.Entropy.cmi

/-- Everything outside the screening layer is irrelevant once the
layer has been added to the far side. -/
private theorem localize (hν : IsFreeBoundaryState betaChi ν) (X : ℝ) {V N J P Q : Finset Site}
    {Y : Panel} (hV : neighborhood V ⊆ N) (hP : P ⊆ V) (hY : Y.support ⊆ V) (hQ : Disjoint Q V) :
    mi (Ramp.White.table hν X).H (truth P) (truth J ∪ Y.read) (truth Q) ≤
      mi (Ramp.White.table hν X).H (truth (P \ (J ∩ N))) (truth (J ∩ N) ∪ Y.read)
        (truth ((N \ V) \ (J ∩ N))) := by
  let T := Ramp.White.table hν X
  let K := J ∩ N
  let F := J \ N ∪ Q
  have hvn : V ⊆ N := (subset_neighborhood V).trans hV
  have hF : Disjoint F V := disjoint_union_left.mpr
    ⟨disjoint_left.mpr fun x hx hv => (mem_sdiff.mp hx).2 (hvn hv),hQ⟩
  have hE : Disjoint (N \ V ∪ F) V := disjoint_union_left.mpr ⟨sdiff_disjoint,hF⟩
  have h₀ := T.ssa.cmi_le_chain (A := truth P) (B := truth K ∪ Y.read) (C := truth (J \ N))
    (D := truth Q) (by
      intro i hi
      obtain ⟨hp,hj⟩ := mem_inter.mp hi
      exact (disjoint_left.mp (Ramp.truth_disjoint (disjoint_left.mpr fun x hx hy =>
        (mem_sdiff.mp hy).2 (hvn (hP hx)))) hp hj).elim)
  have hj : truth K ∪ Y.read ∪ truth (J \ N) = truth J ∪ Y.read := by
    rw [union_right_comm,← Ramp.truth_union]
    unfold K
    rw [union_comm (J ∩ N),sdiff_union_inter]
  rw [hj,← Ramp.truth_union] at h₀
  have h₁ : mi T.H (truth P) (truth K ∪ Y.read) (truth F) ≤
      mi T.H (truth P) (truth K ∪ Y.read) (truth (N \ V ∪ F)) :=
    T.ssa.cmi_mono (B := truth K ∪ Y.read) (Subset.refl (truth P))
    (image_mono Sum.inl (subset_union_right : F ⊆ N \ V ∪ F))
    (Ramp.truth_disjoint (hE.symm.mono_left hP))
  have h₂ := cmi_chain T.H (truth P) (truth K ∪ Y.read) (truth (N \ V)) (truth F)
  rw [← Ramp.truth_union] at h₂
  have h₃ : mi T.H (truth P) (truth K ∪ Y.read ∪ truth (N \ V)) (truth F) ≤ 0 := by
    let E := K ∪ N \ V
    have hb : truth K ∪ Y.read ∪ truth (N \ V) = truth E ∪ Y.read := by
      rw [union_right_comm,← Ramp.truth_union]
    rw [hb,cmi_symm]
    refine (T.ssa.cmi_mono_right (image_mono Sum.inl hP) (by
      intro i hi
      obtain ⟨hf,hv⟩ := mem_inter.mp hi
      exact (disjoint_left.mp (Ramp.truth_disjoint hF) hf hv).elim)).trans ?_
    change mi T.H (truth F) (truth E ∪ Y.read) (truth V) ≤ 0
    have hc := cmi_chain T.H (truth F) (truth E) Y.read (truth V)
    have hc' := cmi_chain T.H (truth F) (truth E) (truth V) Y.read
    have hz : mi T.H (truth F) (truth E) (truth V) = 0 := by
      rw [cmi_symm,T.exact_cost]
      refine Ramp.cut hν hF.symm (hV.trans fun x hx => ?_)
      by_cases hv : x ∈ V
      · exact mem_union_right _ hv
      exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hx,hv⟩))
    have hy : mi T.H (truth F) (truth E ∪ truth V) Y.read = 0 := by
      apply T.private_channels
      rw [Ramp.sites_read]
      exact fun i hi => mem_union_right _ ((Ramp.mem_truth _ _).mpr (hY hi))
    have hp := T.ssa.cmi_nonneg_of_disjoint (B := truth E) (Ramp.truth_read F Y)
    rw [union_comm (truth V)] at hc'
    linarith only [hc,hc',hz,hy,hp]
  have h₄ : mi T.H (truth P) (truth K ∪ Y.read) (truth (N \ V)) =
      mi T.H (truth (P \ K)) (truth K ∪ Y.read) (truth ((N \ V) \ K)) := by
    have hl (A : Finset Site) : truth A ∪ (truth K ∪ Y.read) =
        truth (A \ K) ∪ (truth K ∪ Y.read) := by
      rw [← union_assoc,← union_assoc,← Ramp.truth_union,← Ramp.truth_union,sdiff_union_self_eq_union]
    unfold UniqueCFT.Entropy.cmi
    rw [hl P,union_comm _ (truth (N \ V)),hl (N \ V),union_comm (truth ((N \ V) \ K)),
      union_assoc (truth (P \ K)),union_assoc (truth (P \ K)),
      union_comm (truth K ∪ Y.read) (truth (N \ V)),hl (N \ V),
      union_comm (truth ((N \ V) \ K))]
  change mi T.H (truth P) (truth J ∪ Y.read) (truth Q) ≤
    mi T.H (truth (P \ K)) (truth K ∪ Y.read) (truth ((N \ V) \ K))
  linarith only [h₀,h₁,h₂,h₃,h₄]

theorem relay (hν : IsFreeBoundaryState betaChi ν) : Arm.Opening.Guard.Relay hν := by
  classical
  intro k b ε hε
  obtain ⟨o,_⟩ := Origin.choose hν zero_lt_one 1 2
  obtain ⟨Z,hZ⟩ := trials o (40000 * (|b|+1) * k) (by positivity)
  let d := raise o.d Z
  have hlim : Tendsto (fun x : ℝ => d.limit x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop d.pos)
  obtain ⟨x,hx,hxe⟩ := ((eventually_ge_atTop d.H).and (hlim.eventually_le_const hε)).exists
  have h2 : 2 ≤ x := d.two.trans hx
  have hx' : 0 < x := by linarith
  refine ⟨(2*x)^d.p,min (1/8) ((2*x)^(-(4*o.a.β))),by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ⌈(2*x)^(4*d.p)⌉₊] with r hr
  intro a J hJ
  have hr' : (2*x)^(4*d.p) ≤ (r:ℝ) := Nat.ceil_le.mp hr
  have hxr : x ≤ (r:ℝ) := (show x ≤ 2*x by linarith).trans
    ((le_self_pow₀ (by linarith) (by have := d.degree; omega)).trans hr')
  let N := move a (box (2*r+1))
  let V := move a (box (2*r))
  let K := J ∩ N
  have hb₁ : ball a r 1 = move a (box r) := by simp [ball]
  have hb₂ : ball a r 2 = V := by
    unfold ball V
    rw [show (2:ℝ) * r = ↑(2*r) by norm_cast, Nat.floor_natCast]
  let g : Gap a r K := ⟨1,2,le_rfl,by norm_num,le_rfl,move a (box r) \ K,(N \ V) \ K,
    by rw [hb₁]; exact sdiff_subset,by rw [hb₂]; exact sdiff_disjoint.mono_left sdiff_subset,
    sdiff_disjoint,sdiff_disjoint⟩
  have hw : g.width = 1 := by norm_num [Gap.width,g]
  obtain ⟨n,hn,hn'⟩ := choose_ratio hx' hxr
  have h1 : 1 ≤ ratio r n := by linarith
  have hm : ratio r n ^ (4*d.p) ≤ (r:ℝ) :=
    (pow_le_pow_left₀ (by linarith) hn'.le _).trans hr'
  have he : Ready d r g.width (ratio r n) := ⟨hx.trans hn,
    (pow_le_pow_right₀ h1 (by omega)).trans hm,by rw [hw]; simpa using h1⟩
  obtain ⟨m,_,hl,hu⟩ := he.child hm
  have hs := he.next g.width_pos hl hu hm
  have hT : Thin K (40000 * (|b|+1) * k) := (hJ.mono inter_subset_left).thin
  have hp : Ramp.PointBound (Ramp.White.table hν (boxSum ν r)) r d.C :=
    Ramp.White.point_bound hν r o.base
  obtain ⟨L,hL,el,_⟩ := (hZ.step hT).panel hν hp m g.left (by rw [g.left_width]; exact hs)
  obtain ⟨R,hR,er,_⟩ := (hZ.step hT).panel hν hp m g.right (by rw [g.right_width]; exact hs)
  obtain ⟨Ω,inst,t,ht⟩ := hZ g hT ⟨(le_max_left _ _).trans he.large,he.radius,he.width⟩
    ((le_max_right _ _).trans he.large) hm L R (Ramp.Panel.relax hL (he.cap hl hu))
    (Ramp.Panel.relax hR (he.cap hl hu))
  obtain ⟨Y,hY,ey⟩ := select t d.constant
    (by have h : 4 ≤ ratio r n ^ o.d.α := he.power; linarith) hL.1 hR.1
  have hYm : Y.support ⊆ g.middle := hY.1.trans t.inner
  have hYb : Y.support ⊆ V \ move a (box r) := by
    have h := hYm.trans g.middle_band
    change _ ⊆ ball a r 2 \ ball a r 1 at h
    rwa [hb₁,hb₂] at h
  refine ⟨Y,⟨hYb,fun i hi => ⟨(hY.2 i hi).1,(hY.2 i hi).2.trans
    (pow_le_pow_left₀ (by linarith) hn'.le _)⟩⟩,?_,?_⟩
  · intro z hz y hy
    by_cases hN : y ∈ N
    · refine le_trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos (by linarith) hn'.le (by linarith [o.a.pos])))
        (Nat.cast_nonneg r)) (ht z (hY.1 hz) y (mem_inter.mpr ⟨hy,hN⟩))
    have h₁ : dist z a ≤ (15/8:ℝ) * r := by
      have h := (in_ball (by unfold Gap.high; rw [hw]; norm_num [g])).mp (mem_sdiff.mp (hYm hz)).1
      have hh : g.high = 15/8 := by unfold Gap.high; rw [hw]; norm_num [g]
      rwa [hh] at h
    have h₂ : (2*r+1 : ℕ) < dist y a := lt_of_not_ge fun h => hN (in_cube.mpr h)
    push_cast at h₂
    rw [← dist_eq_norm]
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg r)).trans ?_
    linarith [dist_triangle y z a,dist_comm y z]
  intro P Q hP hQ
  have hV : neighborhood V ⊆ N := neighbor_ball a (2*r)
  have hPV : P ⊆ V := hP.trans (cube_mono (by omega))
  refine (localize hν (boxSum ν r) hV hPV (hYb.trans sdiff_subset) hQ).trans ?_
  have hfin := ey.trans ((add_le_add (add_le_add el er) le_rfl).trans (he.join hl))
  have hdl : d.limit (ratio r n) ≤ d.limit x := div_le_div_of_nonneg_left (by positivity)
    (Real.rpow_pos_of_pos hx' _) (Real.rpow_le_rpow hx'.le hn d.pos.le)
  refine le_trans ?_ (hfin.trans (hdl.trans hxe))
  exact (Ramp.White.table hν (boxSum ν r)).ssa.cmi_mono
    (image_mono Sum.inl (sdiff_subset_sdiff hP (Subset.refl _))) (Subset.refl _)
    (Ramp.truth_disjoint g.apart)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
