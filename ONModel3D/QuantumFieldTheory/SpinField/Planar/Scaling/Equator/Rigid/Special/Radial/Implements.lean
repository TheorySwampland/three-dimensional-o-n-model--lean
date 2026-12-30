module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Fixed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The full statement for a conserved germ on a space with a symmetry group:
the current implements the time translation on every smooth local operator. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set UniqueCFT.Geometry.Wedge
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
open scoped Topology InnerProductSpace

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H} {net net' : Set ℂ → VonNeumannAlgebra H}
    {A B : ℝ → VonNeumannAlgebra H} {Ω : H} {j : E →ₗᵢ[ℂ] H} {D : VonNeumannAlgebra H}
    {g : Germ R heat (Fin 3)} {hR : Shift R}
    {hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v)} {hc : Clock (time R) heat}

/-- The field commutes with a symmetry which commutes with the germ and the translations. -/
theorem field_fixed {u : Motion H} (hg : ∀ k a, 0 < a → ∀ v, u (g.op k a a v) = g.op k a a (u v))
    (hu : ∀ p v, u (R p v) = R p (u v)) (h : Fin 3 → Test) (v : orbit (time R))
    (hv : u v.val = v.val) : u ((g.heated hR hT).field hc h v) = (g.heated hR hT).field hc h v := by
  have h₁ := (u.continuous.tendsto _).comp ((g.heated hR hT).field_tendsto hc h v)
  refine tendsto_nhds_unique h₁ (((g.heated hR hT).field_tendsto hc h v).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with a ha
  change smeared hR (fun k => g.op k a a) h v.val = u (smeared hR (fun k => g.op k a a) h v.val)
  let L := u.toLinearIsometry.toContinuousLinearMap
  change _ = L (MeasureTheory.integral MeasureTheory.volume fun p => slice R (fun k => g.op k a a) h v.val p)
  rw [← L.integral_comp_comm (slice_integrable hR _ h v.val)]
  refine MeasureTheory.integral_congr_ae (.of_forall fun p => ?_)
  change ∑ k : Fin 3, (_ : H) = L (∑ k : Fin 3, (_ : H))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [L.map_smul_of_tower]
  change _ = _ • u (R p (g.op k a a (R (-p) v.val)))
  rw [hu,hg k a ha,hu,hv]

/-- The normalization can be tested inside a fixed subspace, provided both
the vacuum vector of the operator and the defect belong to that subspace. -/
@[expose] def Germ.Normalized (g : Germ R heat (Fin 3)) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v)) (hc : Clock (time R) heat)
    (Ω : H) (A B : ℝ → VonNeumannAlgebra H) (M : Set H) : Prop :=
  ∀ (hL : Localized Ω (g.heated hR hT) hc (fun i : {r : ℝ // 0 < r} => A i.val)
    (fun i => B i.val) (fun i => window i.val i.property)),
    ∀ {i Z} (hZ : Z ∈ hL.current.ops i), Z Ω ∈ M → hL.current.defect hZ hL.current.base ∈ M →
      hL.current.defect hZ hL.current.base = 0

/-- Normalization on the magnetic image determines the current on the whole space. -/
theorem Germ.implements_of_normalized (hd : g.Conserved hR hT) (hg : g.Local net') (hr : g.Real)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪heat a v,w⟫_ℂ = ⟪v,heat a w⟫_ℂ)
    (hU : Group (time R)) (hs : Strong (time R)) (hΩ : ∀ t, time R t Ω = Ω)
    (hO : Regions R net' Ω A B) (hn : Nested R net A)
    (m : Magnetic Ω net j D) (h : Ambient Ω net) (f : Frames Ω net j D)
    (hu : ∀ u : stabilizer net j, (∀ p v, u.val (R p v) = R p (u.val v)) ∧
      ∀ k a, 0 < a → ∀ v, u.val (g.op k a a v) = g.op k a a (u.val v))
    {V : Motion H} (d : Dilation g A Ω V 2)
    (hV : Symmetric net j V.toLinearIsometry.toContinuousLinearMap)
    (hnorm : g.Normalized hR hT hc Ω A B (Set.range j))
    {r : ℝ} (hr' : 0 < r) {X : H →L[ℂ] H} (hX : X ∈ smooth (time R) (A r)) (v : orbit (time R)) :
    derive (time R) X v = (g.heated hR hT).field hc (window r hr') ⟨X v,smooth_orbit hX v.property⟩ -
      X ((g.heated hR hT).field hc (window r hr') v) := by
  let hL := g.localized hR hT hc hg hr hd hsym hU hΩ hO
  have hfix (i : {r : ℝ // 0 < r}) (u : stabilizer net j) (w : orbit (time R)) (hw : u.val w.val = w.val) :
      u.val (hL.current.field i w) = hL.current.field i w :=
    field_fixed (hc := hc) (hu u).2 (hu u).1 _ w hw
  have hbase (u : stabilizer net j) : u.val Ω = Ω := m.fixed u.property
  refine (sub_eq_zero.mp (hL.implements hU hs m h hn (fun u t => (hu u).1 (t,0)) hO.mono
    (fun i u => hfix i u _ (hbase u)) (fun i Z hZs hZ => ?_) d (by norm_num) hV (i := ⟨r,hr'⟩) hX v))
  refine hnorm hL hZ ((m.fixed_iff h f _).mp fun u => ?_) ((m.fixed_iff h f _).mp fun u => ?_)
  · rw [hZs u Ω,hbase]
  have hZΩ : u.val (Z Ω) = Z Ω := by rw [hZs u Ω,hbase]
  have hder : u.val (derive (time R) Z Ω) = derive (time R) Z Ω := by
    have h₁ : derive (time R) Z Ω = energy (time R) (Z Ω) := derive_vacuum hZ hΩ
    have h₂ : (fun t => u.val (time R t (Z Ω))) = fun t => time R t (Z Ω) := by
      funext t
      exact ((hu u).1 (t,0) (Z Ω)).trans (congrArg (time R t) hZΩ)
    have hdiff : HasDerivAt (fun t => time R t (Z Ω)) (deriv (fun t => time R t (Z Ω)) 0) 0 :=
      ((mem_orbit.mp (smooth_orbit hZ (fixed_orbit hΩ))).differentiable (by simp) 0).hasDerivAt
    have h₃ := (u.val.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) hdiff
    have h₄ : u.val (deriv (fun t => time R t (Z Ω)) 0) = deriv (fun t => time R t (Z Ω)) 0 :=
      (h₃.congr_of_eventuallyEq (.of_forall fun t => (congrFun h₂ t).symm)).unique hdiff
    rw [h₁,energy,map_smul,h₄]
  change u.val (derive (time R) Z Ω - (hL.current.field i ⟨Z Ω,_⟩ - Z (hL.current.field i hL.current.base))) = _
  rw [map_sub,map_sub,hder]
  have e₁ := hfix i u ⟨Z Ω,smooth_orbit hZ (fixed_orbit hΩ)⟩ hZΩ
  have e₂ := hfix i u hL.current.base (hbase u)
  exact congrArg (derive (time R) Z Ω - ·) (congrArg₂ (· - ·) e₁ ((hZs u _).trans (congrArg Z e₂)))

/-- Flux normalization on a total family of local operators. -/
theorem Germ.normalized_of_family (hd : g.Conserved hR hT) (hg : g.Local net')
    (hO : Regions R net' Ω A B) (hs : Strong (time R))
    (hheat : ∀ a, 0 < a → heat a Ω = Ω) {V : Motion H} (d : Dilation g A Ω V 2)
    {S : Set (H →L[ℂ] H)} (hS : ∀ X ∈ S, ∃ r, 0 < r ∧ X ∈ A r ∧ ∀ q ≥ r, g.Flux X Ω q)
    {M : Set H} (hspan : M ⊆ closure (Submodule.span ℂ ((fun X : H →L[ℂ] H => X Ω) '' S) : Set H)) :
    g.Normalized hR hT hc Ω A B M :=
  fun hL {_i _Z} hZ _ hz => family_zero hL hd hg hO hs hheat d hS hZ (hspan hz)

/-- A conserved local germ of dimension three implements the time translation
on every smooth local operator. The only information on the normalization is the
flux around a family of bounded operators which is total in the magnetic space. -/
theorem Germ.implements (hd : g.Conserved hR hT) (hg : g.Local net') (hr : g.Real)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪heat a v,w⟫_ℂ = ⟪v,heat a w⟫_ℂ)
    (hU : Group (time R)) (hs : Strong (time R)) (hΩ : ∀ t, time R t Ω = Ω)
    (hheat : ∀ a, 0 < a → heat a Ω = Ω) (hO : Regions R net' Ω A B) (hn : Nested R net A)
    (m : Magnetic Ω net j D) (h : Ambient Ω net) (f : Frames Ω net j D)
    (hu : ∀ u : stabilizer net j, (∀ p v, u.val (R p v) = R p (u.val v)) ∧
      ∀ k a, 0 < a → ∀ v, u.val (g.op k a a v) = g.op k a a (u.val v))
    {V : Motion H} (d : Dilation g A Ω V 2)
    (hV : Symmetric net j V.toLinearIsometry.toContinuousLinearMap) {S : Set (H →L[ℂ] H)}
    (hS : ∀ X ∈ S, ∃ r, 0 < r ∧ X ∈ A r ∧ ∀ q ≥ r, g.Flux X Ω q)
    (hspan : Set.range j ⊆ closure (Submodule.span ℂ ((fun X : H →L[ℂ] H => X Ω) '' S) : Set H))
    {r : ℝ} (hr' : 0 < r) {X : H →L[ℂ] H} (hX : X ∈ smooth (time R) (A r)) (v : orbit (time R)) :
    derive (time R) X v = (g.heated hR hT).field hc (window r hr') ⟨X v,smooth_orbit hX v.property⟩ -
      X ((g.heated hR hT).field hc (window r hr') v) :=
  g.implements_of_normalized hd hg hr hsym hU hs hΩ hO hn m h f hu d hV
    (g.normalized_of_family hd hg hO hs hheat d hS hspan) hr' hX v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
