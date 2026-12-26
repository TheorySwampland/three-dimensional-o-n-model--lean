module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Range
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Stage.Result

/-! The cone estimate follows from the ordered time law of single arrival states. The rate and the opening precede the wave parameters, and the constant precedes the length of the interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Experiment
open Bridge Threshold
open Critical (Spacing slidingConstant slidingConstant_pos)
open Bridge.Prediction (Shrink)
open Long.Profile (Selected)
open Long.Stage (Mean ConeBound ConeEstimate atIndex at_valid full)
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Spacing → SpinConfiguration 2 → Field 2}
  {K V c A d η ξ τ ρ δ : ℝ} {M B D L k₀ k J : ℕ} {r : Demand}

theorem collect {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (m : ℝ≥0∞) :
    ENNReal.ofReal x * m + ENNReal.ofReal y * (ENNReal.ofReal w * m) =
      ENNReal.ofReal (x+y*w) * m := by
  rw [ENNReal.ofReal_add hx (mul_nonneg hy hw),ENNReal.ofReal_mul hy,add_mul,mul_assoc]

/-- The bound at every depth of one long interval. -/
theorem cone_bound_on {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν)
    (hq : Long.Profile.Quiet ν P) (h : SurvivalOn ν η ρ ξ M r V c A P)
    (hr : r.Ample) (hξ : 0 ≤ ξ) (hV : 0 < V) (hA : 0 < A)
    (hη : 0 < η) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hτ : 0 < τ) (hτ' : τ < 1)
    (hB : Shrink ν B) (hM : B*16 ≤ M) (hK : (M:ℝ)+2 ≤ K) (hK' : 17 ≤ K)
    (hd : 0 < d) (hmean : ∀ᶠ v in atTop, Height.Local.outerRecord ν v → Mean ν d v)
    (hD : K+2 ≤ D) (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 < δ)
    (hs : δ + 1/(k₀:ℝ)^2 ≤ 1/1000000) (L J : ℕ) :
    Stage.ConeBoundOn ν K D L k₀ η τ δ J k V c (2*A/d) ξ P := by
  obtain ⟨ε,hε,hgood⟩ := h.range hν k
  have hg := growth_dyadicLog (boxSum_pos hν) slidingConstant_pos (fun _ _ => boxSum_scale hν)
  let C := Real.logb 2 slidingConstant
  let t := (2:ℝ)^((k:ℝ)+C/2)
  have ht : 0 < t := by unfold t; positivity
  have hBK : (↑(B*16:ℕ):ℝ)+1 ≤ K := by
    have : (↑(B*16:ℕ):ℝ) ≤ M := by exact_mod_cast hM
    linarith
  obtain ⟨I,R₁,hrec⟩ := Stage.recovery_on hν hq hρ hρ' hB hBK hk₀ hk hη.le hτ hτ'
    (show 0 < ε*(A/d/t) by positivity) L δ J
  obtain ⟨R₂,hR₂⟩ := eventually_atTop.mp (hgood.and (hmean.and (eventually_ge_atTop k)))
  refine ⟨I,max R₁ R₂,.of_forall fun N _ l hL => ?_⟩
  filter_upwards [hrec N l hL,Local.room L N M,Local.room L N (B*16),
    (eventually_all_finset (Finset.range (N+1))).mpr fun v _ =>
      (eventually_all_finset (box ((L+1)*2^N))).mpr fun o _ => hr v o] with Λ hΛ hroom hroom' hwide a ha
    i hi hiI hiR hlong hscope
  obtain ⟨hv₁,hv₂⟩ := max_le_iff.mp hiR
  let z := atIndex a L N K δ τ k₀ k J l i hi
  have hz : z.Valid := at_valid hL ((by norm_num : (8:ℝ) ≤ 17).trans hK') hδ hk₀ hk hs hi hlong a L τ
  have hvalid := hL.valid l[i] (List.getElem_mem hi)
  rw [Segment.Valid,ite_eq_left hlong] at hvalid
  have hsel : Selected ν η z.s.v := hvalid.2
  obtain ⟨hgd,hmn,hkv⟩ := hR₂ _ hv₂
  have hfull : z.Full d := full hν hB rfl hroom' (hL.bounded _ (List.getElem_mem hi)) hBK
    (hmn (hsel.weak hη.le))
  have hloss := (hΛ a i hi hiI hv₁ hscope).entrance hz hK'
  have hstart : ∀ x ∈ z.ends, ¬z.hit x z.start := fun x hx =>
    Local.pole_outside (show (0:ℝ) ≤ K by linarith) hD ha hx (hL.bounded _ (List.getElem_mem hi))
  intro j hj hj'
  have hjk : j ≤ k := hj
  let m := j - delay ξ k
  have hm : m ≤ k := (Nat.sub_le _ _).trans hjk
  let W := (2:ℝ)^(ξ*m) * rootMass (boxSum ν) z.s.v m
  have hroot := rootMass_pos (boxSum_pos hν) z.s.v m
  have hW : 0 < W := mul_pos (by positivity) hroot
  have hrow := cone_row hz hν hfull hd hK hroom rfl (hL.bounded _ (List.getElem_mem hi)) hstart
    hV.le (mul_pos hA hW).le hε (show delay ξ k ≤ j by omega) (hgd hscope m hm (by omega))
    fun x hx => hwide _ (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hL.bounded _ (List.getElem_mem hi)))) x.val (by
        rw [StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff]
        intro t
        have he := (Crossing.mem_ends.mp (show x ∈ Crossing.ends Λ L (2^N) from hx)).2 t
        exact ⟨he.1,he.2.le⟩)
  rw [← hz.incoming] at hloss
  have hbulk := Margin.bulk_pos hν z.s.v
  have hsmall : A/d/t ≤ A*W/d := by
    have h₁ := rootMass_lower (boxSum_pos hν) hg (hm.trans hkv)
    have h₂ : (2:ℝ)^((m:ℝ)+C/2) ≤ t := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by have : (m:ℝ) ≤ k := by exact_mod_cast hm
          linarith)
    have h₃ : 1 ≤ t * rootMass (boxSum ν) z.s.v m := h₁.trans (mul_le_mul_of_nonneg_right h₂ hroot.le)
    have h₄ : rootMass (boxSum ν) z.s.v m ≤ W := le_mul_of_one_le_left hroot.le
      (Real.one_le_rpow (by norm_num) (by positivity))
    have h₅ := h₃.trans (mul_le_mul_of_nonneg_left h₄ ht.le)
    rw [div_div,div_le_div_iff₀ (by positivity) hd]
    have h₆ := mul_le_mul_of_nonneg_left h₅ (mul_pos hA hd).le
    linarith only [h₆]
  refine hrow.trans ((add_le_add le_rfl (mul_le_mul_right hloss _)).trans ?_)
  rw [collect (by positivity) (by positivity) (show 0 ≤ ε*(A/d/t)*Margin.bulk ν z.s.v by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have he : 1/(ε*Margin.bulk ν z.s.v) * (ε*(A/d/t)*Margin.bulk ν z.s.v) = A/d/t := by
    have := hbulk.ne'
    field_simp
  change A*W/d + 1/(ε*Margin.bulk ν z.s.v) * (ε*(A/d/t)*Margin.bulk ν z.s.v) ≤ 2*A/d*W
  rw [he]
  refine (add_le_add le_rfl hsmall).trans_eq ?_
  ring

/-- For the unrestricted estimate each admissible long segment is selected. -/
theorem cone_bound (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (h : Survival ν η ρ ξ M r V c A) (hr : r.Ample) (hξ : 0 ≤ ξ) (hV : 0 < V) (hA : 0 < A)
    (hη : 0 < η) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hτ : 0 < τ) (hτ' : τ < 1)
    (hB : Shrink ν B) (hM : B*16 ≤ M) (hK : (M:ℝ)+2 ≤ K) (hK' : 17 ≤ K)
    (hd : 0 < d) (hmean : ∀ᶠ v in atTop, Height.Local.outerRecord ν v → Mean ν d v)
    (hD : K+2 ≤ D) (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 < δ)
    (hs : δ + 1/(k₀:ℝ)^2 ≤ 1/1000000) (L J : ℕ) :
    ConeBound ν K D L k₀ η τ δ J k V c (2*A/d) ξ := by
  obtain ⟨I,R,hb⟩ := cone_bound_on hν (Profile.Quiet.of_vanishing hν hF hW (Selected ν η)) h
    hr hξ hV hA hη hρ hρ' hτ hτ' hB hM hK hK' hd hmean hD hk₀ hk hδ hs L J
  refine ⟨I,R,?_⟩
  filter_upwards [hb] with N hn hrec l hl
  filter_upwards [hn hrec l hl] with Λ hΛ a ha i hi hiI hiR hlong
  refine hΛ a ha i hi hiI hiR hlong ?_
  have hv := hl.valid l[i] (List.getElem_mem hi)
  rw [Segment.Valid,ite_eq_left hlong] at hv
  exact hv.2

/-- The two open inputs: the time law of the arrival states and the
survival of the continuous cone potential. -/
theorem cone_estimate (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F)
    (hs : ∃ M : ℕ, ∀ η : ℝ, 0 < η → η < 1/8 →
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 3 ∧ StateLimit ν η M ρ)
    (hp : PotentialBound) : ∀ᶠ K : ℝ in atTop, ConeEstimate ν K := by
  obtain ⟨M₀,hs⟩ := hs
  obtain ⟨B,hB⟩ := Bridge.Prediction.shrink hν
  obtain ⟨d,hd,hmean⟩ := Local.mean hν
  let M := max M₀ (B*16)
  filter_upwards [eventually_ge_atTop ((M:ℝ)+2),eventually_ge_atTop (17:ℝ)] with K hK hK' D L hD _
    k₀ hk₀ η hη hη' τ hτ hτ' ξ hξ _
  obtain ⟨ρ,hρ,hρ',hlim⟩ := hs η hη hη'
  obtain ⟨r,ha,hr⟩ := hlim.mono (le_max_left M₀ (B*16))
  obtain ⟨V,c,A,hV,hc,hc',hA,h⟩ := survival hν hF hW hη hη' hξ hB (le_max_right M₀ (B*16)) hr hp
  refine ⟨V,c,hV,hc,hc',fun δ J hδ hsm => ⟨2*A/d,by positivity,?_⟩⟩
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact cone_bound hν hF hW h ha hξ.le hV hA hη hρ hρ' hτ hτ' hB (le_max_right ..) hK hK' hd hmean
    hD hk₀ hk hδ hsm L J

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
