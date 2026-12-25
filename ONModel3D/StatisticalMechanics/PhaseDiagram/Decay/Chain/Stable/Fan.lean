module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Quadratic

/-! The inequality of the half plane for the labels near all double labels, item 9 of
decay-vanish.md, section four. At coefficients whose inverses are `η + i ω` the linear form tends
to a positive number, so the real part of the quadratic form is not negative in the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {L M m : ℕ}
  {p : Space} {q : Fin m → Space} {r : ℝ}

theorem good_poles (h : Generic r p q) (hp : ‖p‖ < L) (hq : ∀ k, ‖q k‖ < L) (a : Fin m → ℂ)
    (κ : Kind) : Good L (⟨p,0,κ⟩ :: poles (List.ofFn fun k => (q k,a k))) := by
  obtain ⟨h1,h2,⟨c,hc⟩,h3⟩ := h
  have hm {y : Cell} (hy : y ∈ poles (List.ofFn fun k => (q k,a k))) :
      ∃ k, y = ⟨q k,0,.double false⟩ := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    obtain ⟨k,rfl⟩ := (List.mem_ofFn' _ _).mp hv
    exact ⟨k,rfl⟩
  refine ⟨List.pairwise_cons.mpr ⟨fun y hy => ?_,?_⟩,fun x hx hr => ?_,fun x hx _ => ?_,
    fun x hx => ?_⟩
  · obtain ⟨k,rfl⟩ := hm hy
    exact fun _ => ⟨rfl,(h1 k).1⟩
  · rw [poles,List.pairwise_map,List.pairwise_ofFn]
    exact fun k l hkl _ => ⟨rfl,(h2 k l hkl.ne).1⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact absurd rfl hr
    · obtain ⟨k,rfl⟩ := hm hx
      exact absurd rfl hr
  · rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨c,fun y hy _ hb => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd rfl hb
      · obtain ⟨l,rfl⟩ := hm hy
        exact hc l
    · obtain ⟨k,rfl⟩ := hm hx
      obtain ⟨d,hd,hd'⟩ := h3 k
      refine ⟨d,fun y hy _ hb => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hd
      · obtain ⟨l,rfl⟩ := hm hy
        exact hd' l fun hl => hb (by rw [hl])
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hp
    · obtain ⟨k,rfl⟩ := hm hx
      exact hq k

theorem good_fan (h : Generic r p q) (hp : ‖p‖ < L) (hq : ∀ k, ‖q k‖ < L) (a : Fin m → ℂ) (b : ℂ)
    (κ : Kind) : Good L (cells (fan M p b (List.ofFn fun k => (q k,a k))) ++
      ⟨p,0,κ⟩ :: poles (List.ofFn fun k => (q k,a k))) := by
  refine good_append (good_poles h hp hq a κ) (fun y hy => ?_)
    (rank_pairwise p (tower_pairwise M _ _) fun x hx => (tower_mem hx).1) fun x hx => ?_
  · rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · obtain ⟨v,-,rfl⟩ := List.mem_map.mp hy
      rfl
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
      exact ⟨ladder_rank hw,⟨_,rfl⟩,hp⟩
    · obtain ⟨-,h2,v,hv,h3,-⟩ := tower_mem hu
      obtain ⟨k,rfl⟩ := (List.mem_ofFn' _ _).mp hv
      exact ⟨fan_rank hu,h2,h3 ▸ hq k⟩

theorem inv_tame (hp : Positive i j ν) {c : ℂ} (hc : c ≠ 0) :
    Tame fun x => (c * coefficient i j ν x.2 : ℂ)⁻¹ := by
  obtain ⟨a,b,ha,h⟩ := hp
  refine Asymptotics.IsBigO.of_bound (‖c‖⁻¹ * a⁻¹) ((near_snd.eventually h).mono fun x hx => ?_)
  rw [norm_one,mul_one,norm_inv,norm_mul,mul_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (ha.trans_le hx.1)]
  gcongr
  exact hx.1

theorem scale_tame (hp : Positive i j ν) {c : ℂ} (hc : c ≠ 0) (l : List (Space × ℂ)) :
    Tame fun x => (scale (c * coefficient i j ν x.2) l)⁻¹ := by
  induction l with
  | nil =>
    simp only [scale,List.map_nil,List.prod_nil]
    exact const_tame _
  | cons v l ih =>
    simp only [scale_cons,mul_inv]
    have h1 := inv_tame hp hc
    simp only [mul_inv] at h1
    exact (h1.mul (const_tame _)).mul ih

variable (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (H : Rule i j ν)

include H in
/-- An ordinary label against a residue is the kernel. -/
theorem residue_kernel {c : Space} (hr : 0 < r) (ha : Apart r p c) (hp : ‖p‖ + r < L)
    (hc : ‖c‖ + r < L) :
    Tendsto (fun x => reading i j ν L [⟨c,0,.residue true false⟩,⟨p,0,.single true⟩] x -
      2 * coefficient i j ν x.2 * ‖p - c‖⁻¹) near (𝓝 0) := by
  have hε : 0 < r / 8 := by positivity
  have hV : Placed L r [(c,.residue true false)] := ⟨by simp,by simpa using hc⟩
  obtain ⟨a,ha'⟩ : ∃ a : Fin 3, p a ≠ c a := by
    by_contra! h1
    exact ha.1 (PiLp.ext h1)
  have h1 := spell_expand H.expansion hε (by linarith) hV (u := p) (by simpa using ha)
    ⟨a,by simpa using (ha.2 a).resolve_left ha'⟩ hp true
  have h2 := spell_contract H.null H.constant (V := []) hε (by linarith) hV ⟨0,by simp⟩ true
  have h3 := h1.add ((h2.const_mul ‖p - c‖⁻¹).trans_eq (by rw [mul_zero]))
  rw [add_zero] at h3
  have hW : Placed L r (place [⟨c,0,.residue true false⟩,⟨p,0,.single true⟩] 0) :=
    ⟨by simpa [place,Cell.point] using ha.symm,by simp [place,Cell.point,hp,hc]⟩
  have h4 := reading_base (i := i) (j := j) H.null (by simp) hε (by linarith) hW
  have h5 := h4.add (h3.comp near_snd)
  rw [add_zero] at h5
  refine h5.congr fun x => ?_
  have h6 : read i j ν (spell L (r / 8) (place [⟨c,0,.residue true false⟩,⟨p,0,.single true⟩] 0))
      x.2 = read i j ν (.spot true p :: spell L (r / 8) [(c,.residue true false)]) x.2 := by
    refine read_perm ?_
    simp only [spell,place,Cell.point,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,Kind.pieces,List.cons_append,List.nil_append,Nat.cast_zero,mul_zero,
      zero_smul,add_zero]
    exact List.perm_append_comm (l₁ := [Piece.well true L (r / 8) c,Piece.pole false c])
      (l₂ := [Piece.spot true p])
  have h7 : read i j ν (spell L (r / 8) []) x.2 = 1 := by simp [spell,read,mean,value]
  rw [h6]
  simp only [Function.comp_apply,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Kind.factor,Kind.rest,List.nil_append,Bool.not_false,and_self,ite_true,h7]
  ring

include H in
theorem lower_limit (hr : 0 < r) (hg : Generic r p q) (hp : ‖p‖ + r < L)
    (hq : ∀ k, ‖q k‖ + r < L) {c : ℝ} (hc : c ≠ 0) (η : ℝ) (ω : Fin m → ℝ) :
    Tendsto (fun x => lower i j ν L ((c : ℂ) * coefficient i j ν x.2)
      ⟨η,-(2 / c) * ∑ k, ω k * ‖p - q k‖⁻¹⟩ p (List.ofFn fun k => (q k,(⟨η,ω k⟩ : ℂ)⁻¹)) x -
        ((η * (1 + 2 / c * ∑ k, ‖p - q k‖⁻¹) : ℝ) : ℂ)) near (𝓝 0) := by
  have h1 (k : Fin m) := mul_small ((const_tame ⟨η,ω k⟩).mul
    (inv_tame H.positive (Complex.ofReal_ne_zero.mpr hc)))
      (small_ofReal (residue_kernel H hr (hg.1 k) hp (hq k)))
  have h2 := tendsto_finsetSum Finset.univ fun k _ => h1 k
  rw [Finset.sum_const_zero] at h2
  obtain ⟨α₀,α₁,hα,h3⟩ := H.positive
  refine h2.congr' ?_
  filter_upwards [near_snd.eventually h3] with x h4
  have h5 : (coefficient i j ν x.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα.trans_le h4.1).ne'
  have h6 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  simp only [lower,List.map_ofFn,List.sum_ofFn,Function.comp_def,inv_inv]
  have h7 (k : Fin m) : (⟨η,ω k⟩ : ℂ) * ((c : ℂ) * coefficient i j ν x.2)⁻¹ *
      ((reading i j ν L [⟨q k,0,.residue true false⟩,⟨p,0,.single true⟩] x -
        2 * coefficient i j ν x.2 * ‖p - q k‖⁻¹ : ℝ) : ℂ) =
      (⟨η,ω k⟩ : ℂ) / ((c : ℂ) * coefficient i j ν x.2) *
        (reading i j ν L [⟨q k,0,.residue true false⟩,⟨p,0,.single true⟩] x : ℂ) -
          2 / (c : ℂ) * ((⟨η,ω k⟩ : ℂ) * ((‖p - q k‖⁻¹ : ℝ) : ℂ)) := by
    push_cast
    field_simp
  have h8 : (⟨η,-(2 / c) * ∑ k, ω k * ‖p - q k‖⁻¹⟩ : ℂ) -
      ((η * (1 + 2 / c * ∑ k, ‖p - q k‖⁻¹) : ℝ) : ℂ) =
        -(2 / (c : ℂ) * ∑ k, (⟨η,ω k⟩ : ℂ) * ((‖p - q k‖⁻¹ : ℝ) : ℂ)) := by
    have h9 : 2 / (c : ℂ) = ((2 / c : ℝ) : ℂ) := by push_cast; rfl
    rw [h9]
    apply Complex.ext
    · simp only [Complex.sub_re,Complex.neg_re,Complex.re_ofReal_mul,Complex.re_sum,
        Complex.re_mul_ofReal,Complex.ofReal_re,← Finset.mul_sum]
      ring
    · simp only [Complex.sub_im,Complex.neg_im,Complex.im_ofReal_mul,Complex.im_sum,
        Complex.im_mul_ofReal,Complex.ofReal_im]
      ring
  simp only [h7,Finset.sum_sub_distrib,← Finset.mul_sum]
  linear_combination -h8

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
