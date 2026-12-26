module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Obstruction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Quiet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Rare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing.Confined
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Mass.Integral

/-! On a prefix with sublinear loss, discarding all exceptional
endpoints still leaves enough admissible segments to contradict the
first crossing estimate if all fixed window deficits are rare. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length

open History Filter NonGaussian
open NonGaussian.Budget NonGaussian.Threshold
open NonGaussian.Height NonGaussian.Height.Crossing NonGaussian.Height.Experiment
open Critical (slidingConstant slidingConstant_pos)
open scoped Topology

variable {ν : State} {a : ℕ → ℕ}

theorem not_poor (hν : IsFreeBoundaryState betaChi ν) (ha : Prefix ν a) : ¬ Poor ν a := by
  intro hw
  obtain ⟨M,V,c,hM,hc,hc',h⟩ := Slice.uniform hν
  obtain ⟨K,hK,hret⟩ := ((eventually_ge_atTop ((M:ℝ)+1)).and (all_long hν ha hw)).exists
  have hK' : 1 ≤ K := le_trans (by linarith only [Nat.cast_nonneg (α := ℝ) M]) hK
  obtain ⟨D,hD⟩ := exists_nat_ge (K+2)
  have hD' : 2 ≤ D := by exact_mod_cast (show (2:ℝ) ≤ D by linarith only [hD,hK'])
  obtain ⟨L,d,hL,hd,hl⟩ := confined_lower hν hD'
  have hg := growth_dyadicLog (boxSum_pos hν) slidingConstant_pos (fun _ _ => boxSum_scale hν)
  obtain ⟨θ,hθ,hupper⟩ := ha.upper
  let F := 12 / Real.log 2
  have hF : 0 < F := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have ho := Length.obstruction hg hc hc' hθ F
  obtain ⟨k₀,hsh,hr,h₀,hk₀⟩ := ((h K 3 hK (by norm_num)).and
    ((hret D L hD hL).and (ho.and (eventually_gt_atTop 0)))).exists
  obtain ⟨η,hη,hηo⟩ := (hr.and h₀).exists
  obtain ⟨τ,⟨δ,J,P,b,hb,hskip,hδ,hsm,hstep⟩,hto,hτ⟩ := (hη.and (hηo.and
    ((eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))))).exists
  obtain ⟨k,⟨I,W,hbd⟩,hk,hob⟩ :=
    (hstep.and (hto J (F*δ) (mul_nonneg hF.le hδ))).exists
  have hsub := ha.comp hb
  have herr := hsub.exception hskip
  let A := slidingConstant * (↑(L+1+D:ℕ):ℝ)^2
  let B := expense d
  have hA : 0 < A := by
    have := slidingConstant_pos
    unfold A
    positivity
  have hB : 0 < B := by
    have := NearLeg.factor_pos
    unfold B expense
    positivity
  obtain ⟨n,hbad,hn,hN,hup⟩ :=
    ((hob I (max V W) (Real.logb 2 A + Real.logb 2 B) _ _ hsub.grows herr).and
      ((hsub.grows.eventually hbd).and ((hsub.grows.eventually (eventually_ge_atTop 3)).and
        (hb.tendsto_atTop.eventually hupper)))).exists
  let N := (a ∘ b) n
  have hr := hsub.record n
  obtain ⟨l,had,hok,hlow⟩ := hbad hup
  obtain ⟨Λ,⟨x,y,hea,heb,hconf⟩,hΩ,hv⟩ :=
    ((hl N hN hr).and ((Local.room L N M).and (hn hr l had))).exists
  have ht' : 1/2 ≤ 1-τ/2 := by linarith only [hτ]
  obtain ⟨hdec,hu,hin,hout⟩ := endpoints hν (by omega) hD' hea heb hd hconf had hk₀ hk
    hδ (hsm.trans (by norm_num)) (le_trans (by norm_num) hK') (le_refl 3) law
    ((show (0:ℝ) ≤ 1/2 by norm_num).trans ht')
  suffices ∃ M, MassBounds (mass ν) c τ I (max V W) l M ∧
      -Real.logb 2 (M l.length / M 0) ≤ mass ν N - N + F*δ*longCount l +
        F/(k₀:ℝ)^2 * shortCount l + (Real.logb 2 A + Real.logb 2 B) by
    obtain ⟨M,hm,hupper⟩ := this
    exact (hlow M hm).not_ge hupper
  refine ⟨_, mass_bounds_of_ennreal (D := 12) (δ := δ) (boxSum_pos hν) had hdec
    hA hB hu hin hout le_rfl ?_ ?_⟩
  · intro i hi _ hvi hh
    have hs : short ν l[i].v := by
      by_contra he
      exact hok _ (List.getElem_mem hi) (.inl he)
    exact hsh had hk ht' hδ hsm hΩ hD hea i hi ((le_max_left ..).trans hvi) hs hh
  · intro i hi hit hvi hh
    have hsel := had.valid _ (List.getElem_mem hi)
    rw [Segment.Valid,ite_eq_left hh] at hsel
    have hp : P l[i].v := by
      by_contra he
      exact hok _ (List.getElem_mem hi) (.inr ⟨hsel.2,he⟩)
    exact hv x hea i hi hit ((le_max_right ..).trans hvi) hh hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length
