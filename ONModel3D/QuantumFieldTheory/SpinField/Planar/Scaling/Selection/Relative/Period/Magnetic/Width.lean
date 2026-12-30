module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Locate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Canonical

/-! Restrict the network response to a strip ending at a prescribed
width. The detector derivative is evaluated at that final width, so its
bound is independent of both intermediate widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open Chart Set Filter Module
open Network.Flow (Response)
open scoped Topology

variable {Ω G E : Type} [MeasurableSpace Ω] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {c : Ω → ℝ} {hc : ∀ ω, 0 ≤ c ω} {hm : Measurable c}
    {o : ℝ → Network.Table.Map Ω} {ρ K β : ℝ}
    (R : Response G c hc hm o 0 1 ρ K)
    {P : Network.Table.Map Ω → G →L[ℝ] E} {J : G ≃L[ℝ] E}
    {N : Network.Table.Map Ω → G →L[ℝ] G}

def coordinate (c : Ω → ℝ) (hc : ∀ ω, 0 ≤ c ω) (hm : Measurable c)
    (β : ℝ) (P : Network.Table.Map Ω → G →L[ℝ] E) (a : ℝ) :=
  P ∘ Network.Table.relax c hc hm (a*β) β

def field (β : ℝ) (b a : ℝ) := R.map (a*β) (b*β)

private theorem below {a : ℝ} (hβ : 0 < β) (ha : a ≤ 1) : a*β ≤ β :=
  mul_le_of_le_one_left hβ.le ha

theorem restricts (hβ : 0 < β) (hb : β ≤ 1) :
    Strip.Restricts (T := fun _ => Network.Table.Map Ω) (fun a => o (a*β))
      (fun a b => Network.Table.relax c hc hm (a*β) (b*β))
      (coordinate c hc hm β P) (field R β) := by
  constructor
  · intro a b ha hab h
    exact R.reference _ _ (mul_pos ha hβ).le (mul_le_mul_of_nonneg_right hab.le hβ.le)
      ((below hβ h).trans hb)
  · intro a b ha hab h
    refine Filter.Eventually.of_forall fun x => ?_
    have he := Network.Table.relax_comp c hc hm (mul_le_mul_of_nonneg_right hab.le hβ.le)
      (below hβ h)
    exact congrArg P (DFunLike.congr_fun he x)
  · intro a b d ha hab hbd h
    filter_upwards [Metric.ball_mem_nhds (o (a*β)) R.radius] with x hx
    have e := R.restrict (a*β) (b*β) (d*β) (d*β) (mul_pos ha hβ).le
      (mul_le_mul_of_nonneg_right hab.le hβ.le) (mul_lt_mul_of_pos_right hbd hβ)
      (mul_lt_mul_of_pos_right (hab.trans hbd) hβ) le_rfl ((below hβ h).trans hb) x hx
    rw [Network.Table.relax_self,ContinuousLinearMap.id_comp] at e
    exact e.symm
  · intro a b d ha hab hbd h
    filter_upwards [Metric.ball_mem_nhds (o (a*β)) R.radius] with x hx
    have e := R.restrict (a*β) (a*β) (b*β) (d*β) (mul_pos ha hβ).le le_rfl
      (mul_lt_mul_of_pos_right (hab.trans hbd) hβ) (mul_lt_mul_of_pos_right hab hβ)
      (mul_le_mul_of_nonneg_right hbd.le hβ.le) ((below hβ h).trans hb) x hx
    rw [Network.Table.relax_self] at e
    exact e

open Network.Flow (majorant_affine majorant_shrink majorant_mono exists_majorant)

include R in
private theorem read_bound (hβ : 0 < β) (hb : β ≤ 1) {r k : ℝ} (hr : 0 < r)
    (h : Majorant P (o β) r k) (hj : P (o β) = J.toContinuousLinearMap)
    {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) :
    Majorant (coordinate c hc hm β P a) (o (a*β)) r k ∧
      coordinate c hc hm β P a (o (a*β)) = J.toContinuousLinearMap := by
  let L := Network.Table.relax c hc hm (a*β) β
  have hl : L (o (a*β)) = o β :=
    R.reference _ _ (mul_pos ha.1 hβ).le (below hβ ha.2) hb
  have he : (fun x => P (o β + L (x - o (a*β)))) = coordinate c hc hm β P a := by
    funext x
    rw [map_sub,hl,add_sub_cancel]
    rfl
  refine ⟨?_,(congrArg P hl).trans hj⟩
  rw [← he]
  exact majorant_affine h hr L (Network.Table.contract _ _ _ _ _)

/-- Common geometric bounds for all three maps in the canonical observation. -/
theorem strip_bounds (hβ : 0 < β) (hb : β ≤ 1)
    (hp : AnalyticAt ℝ P (o β)) (hj : P (o β) = J.toContinuousLinearMap)
    (hn : AnalyticAt ℝ N (o β)) :
    ∃ r > (0:ℝ), ∃ k : ℝ,
      (∀ a ∈ Ioc (0:ℝ) 1, Majorant (coordinate c hc hm β P a) (o (a*β)) r k ∧
        coordinate c hc hm β P a (o (a*β)) = J.toContinuousLinearMap) ∧
      (∀ b ∈ Ioc (0:ℝ) 1, ∀ a ∈ Ioo 0 b,
        Majorant (field R β b a) (o (a*β)) r (k/(b-a)) ∧
        ‖field R β b a (o (a*β))‖ ≤ k/(b-a)) ∧ Majorant N (o (1*β)) r k := by
  obtain ⟨r₁,h₁,k₁,hp'⟩ := exists_majorant hp
  obtain ⟨r₂,h₂,k₂,hn'⟩ := exists_majorant hn
  let r := min ρ (min r₁ r₂)
  have hr : 0 < r := lt_min R.radius (lt_min h₁ h₂)
  let k := max (K/β) (max k₁ k₂)
  refine ⟨r,hr,k,fun _ h => ?_,fun b hb' a ha => ?_,?_⟩
  · exact read_bound R hβ hb hr (majorant_mono
      (majorant_shrink hp' hr ((min_le_right _ _).trans (min_le_left _ _)))
      ((le_max_left _ _).trans (le_max_right _ _))) hj h
  · have h := R.bound (a*β) (b*β) (mul_pos ha.1 hβ).le (mul_lt_mul_of_pos_right ha.2 hβ)
      ((below hβ hb'.2).trans hb)
    have hk : K/(b*β-a*β) ≤ k/(b-a) := by
      rw [← sub_mul,mul_comm (b-a),← div_div]
      exact div_le_div_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr ha.2.le)
    exact ⟨majorant_mono (majorant_shrink h.1 hr (min_le_left _ _)) hk,h.2.trans hk⟩
  · rw [one_mul]
    exact majorant_mono (majorant_shrink hn' hr ((min_le_right _ _).trans (min_le_right _ _)))
      ((le_max_right _ _).trans (le_max_right _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
