module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Commutant
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Dense
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Mollify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounded operators with energy flux determine the current on all operators
fixed by the symmetry group: it implements the time translation there. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set UniqueCFT.Geometry.Wedge
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry (stabilizer)
open scoped Topology ContDiff InnerProductSpace

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H} {net : Set ℂ → VonNeumannAlgebra H}
    {A B : ℝ → VonNeumannAlgebra H} {Ω : H}

omit [CompleteSpace H] in
/-- The energy is symmetric on the smooth vectors. -/
theorem energy_symmetric {U : ℝ → Motion H} (h₀ : U 0 = 1) {v w : H} (hv : v ∈ orbit U) (hw : w ∈ orbit U) :
    ⟪v,energy U w⟫_ℂ = ⟪energy U v,w⟫_ℂ := by
  have hd {x : H} (hx : x ∈ orbit U) : HasDerivAt (fun t => U t x) (deriv (fun t => U t x) 0) 0 :=
    ((mem_orbit.mp hx).differentiable (by simp) 0).hasDerivAt
  have h₁ := (hd hv).inner ℂ (hd hw)
  have hc : (fun t => ⟪U t v,U t w⟫_ℂ) = fun _ => ⟪v,w⟫_ℂ := funext fun t => (U t).inner_map_map v w
  rw [hc] at h₁
  have h₂ := h₁.unique (hasDerivAt_const _ _)
  have h₃ (x : H) : U 0 x = x := DFunLike.congr_fun h₀ x
  simp only [h₃] at h₂
  rw [energy,energy,inner_smul_right,inner_smul_left,map_neg,Complex.conj_I,neg_neg]
  linear_combination (-Complex.I) * h₂

variable {g : Germ R heat (Fin 3)} {hR : Shift R}
    {hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v)} {hc : Clock (time R) heat}
    (hL : Localized Ω (g.heated hR hT) hc (fun i : {r : ℝ // 0 < r} => A i.val)
      (fun i => B i.val) (fun i => window i.val i.property))

/-- The algebra of all bounded operators. -/
private def full : VonNeumannAlgebra H where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := by
    change ((Set.univ : Set (H →L[ℂ] H)).centralizer).centralizer = Set.univ
    rw [Set.centralizer_univ]
    exact Set.eq_univ_of_forall fun x => Set.mem_centralizer_iff.mpr fun c hc => hc.comm x

/-- The defect vanishes if it lies in the closed span of the vectors of bounded
operators with energy flux at every large radius. -/
theorem family_zero {B' : ℝ → VonNeumannAlgebra H} (hd : g.Conserved hR hT) (hg : g.Local net)
    (hO : Regions R net Ω A B') (hs : Strong (time R)) (hheat : ∀ a, 0 < a → heat a Ω = Ω)
    {V : Motion H} (d : Dilation g A Ω V 2) {S : Set (H →L[ℂ] H)}
    (hS : ∀ X ∈ S, ∃ r, 0 < r ∧ X ∈ A r ∧ ∀ q ≥ r, g.Flux X Ω q)
    {i : {r : ℝ // 0 < r}} {Z : H →L[ℂ] H} (hZ : Z ∈ hL.current.ops i)
    (hspan : hL.current.defect hZ hL.current.base ∈
      (Submodule.span ℂ ((fun X : H →L[ℂ] H => X Ω) '' S)).topologicalClosure) :
    hL.current.defect hZ hL.current.base = 0 := by
  have hU := hL.group
  let W : Set (orbit (time R)) := {w | ∃ X ∈ S, ∃ r, 0 < r ∧ X ∈ A r ∧ (∀ q ≥ r, g.Flux X Ω q) ∧
    ∃ (γ : ℝ → ℝ) (hγ : ContDiff ℝ ∞ γ) (cγ : HasCompactSupport γ),
      (∀ t, γ t ≠ 0 → |t| ≤ r/8) ∧ w.val = smear hU hs X γ hγ.continuous cγ Ω}
  refine neutral_zero hL d hO.mono (S := W) ?_ (fun w _ v hv => energy_symmetric hU.zero w.property hv) hZ ?_
  · rintro w ⟨X,_,r,hr,hX,hF,γ,hγ,cγ,zγ,hw⟩ r' hr' v _
    let Y := smear hU hs X γ hγ.continuous cγ
    have hl : Tendsto (fun n => ⟪energy (time R) w.val,v⟫_ℂ +
        ⟪Y (hL.current.field (grow r' hr' n) hL.current.base),v⟫_ℂ) atTop (𝓝 ⟪energy (time R) w.val,v⟫_ℂ) := by
      have h₁ := (Y.continuous.tendsto _).comp (vacuum_limit hL d hr')
      rw [map_zero] at h₁
      have h₂ := h₁.inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))
      rw [inner_zero_left] at h₂
      have h₃ := (tendsto_const_nhds (x := ⟪energy (time R) w.val,v⟫_ℂ)).add h₂
      rwa [add_zero] at h₃
    refine hl.congr' ?_
    have hn : ∀ᶠ n : ℕ in atTop, r / r' ≤ 2^n :=
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop _
    filter_upwards [hn] with n hn
    have hq : r ≤ (grow r' hr' n).val := (div_le_iff₀ hr').mp hn
    have hm : smear hU hs X γ hγ.continuous cγ Ω ∈ orbit (time R) := hw ▸ w.property
    have h := current_average g hR hT hc hd hg hO hU hs hL.fixed hheat hr hq hX (hF _ hq) hγ cγ
      (fun t ht => (zγ t ht).trans (by linarith)) hm
    have he : w = ⟨_,hm⟩ := Subtype.ext hw
    change _ = ⟪(g.heated hR hT).field hc (window (grow r' hr' n).val _) w,v⟫_ℂ
    rw [he,h,inner_add_left]
    rfl
  · refine (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_topologicalClosure _)) hspan
    rintro _ ⟨X,hXS,rfl⟩
    obtain ⟨r,hr,hX,hF⟩ := hS X hXS
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨γ,hγ,cγ,zγ,hcl⟩ := smear_close hU hs X (half_pos hε) (show 0 < r/8 by positivity) {Ω}
    have hm : smear hU hs X γ hγ.continuous cγ Ω ∈ orbit (time R) :=
      smooth_orbit (N := full) (smear_smooth hU hs hγ cγ (.of_forall fun _ _ _ => trivial))
        (fixed_orbit hL.fixed)
    refine ⟨_,Submodule.subset_span ⟨⟨_,hm⟩,⟨X,hXS,r,hr,hX,hF,γ,hγ,cγ,fun t ht => (zγ t ht).le,rfl⟩,rfl⟩,?_⟩
    rw [dist_comm,dist_eq_norm]
    exact (hcl Ω (Finset.mem_singleton_self Ω)).trans_lt (half_lt_self hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
