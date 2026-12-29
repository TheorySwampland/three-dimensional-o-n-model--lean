module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Charge
public import UniqueCFT.Conformal.Cap.Angular
public import UniqueCFT.Conformal.Cap.Mean
public import UniqueCFT.Conformal.Cap.WedgeRay
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! The angular mean of the wedge readings of a heated local vector. The
reading is lower semicontinuous in the direction, and opposite directions add
up to the energy, so it is bounded and its mean is half of that sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Cap
open UniqueCFT.Geometry.Sector UniqueCFT.Entropy.Sector
open UniqueCFT.Geometry.Cone (tilted vertical mean turn_pos)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Modular.Table (translation)
open Filter Set MeasureTheory
open scoped Topology Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {ρ τ t θ : ℝ} {x : E}

/-- The reading of the wedge of diameter t in the direction θ. -/
def face (G : Ground E) (x : E) (t θ : ℝ) : ℝ := value G.vacuum x (G.net.alg (wedge t 0 θ))

theorem vertical_wedge_le (ht : 0 < t) (θ : ℝ) : cone (vertical t) ⊆ wedge t 0 θ := by
  refine (cone_anti (tilted_le_vertical ht zero_le_one θ)).trans ?_
  rw [tilted_zero ht]
  exact cap_wedge t θ

theorem opposite_rotate_wedge (t θ : ℝ) : rotate θ '' wedge t 0 π = wedge t 0 (θ+π) := by
  ext p
  obtain ⟨q,rfl⟩ := (rotate θ).surjective p
  rw [rotate_mem_image_iff]
  simp only [wedge, mem_ofPred_eq, projection_pi, projection_add_pi, projection_rotate]
  have h := opposite_rotate θ q
  rw [projection_add_pi, projection_rotate] at h
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

namespace Space

variable (S : Space G T R) (K : Kinematics G)

include S

private theorem turned {O : Set Point} (hO : IsOpen O) (θ : ℝ)
    (h : Regular G.vacuum ((R θ).symm x) (G.net.alg O)) :
    Regular G.vacuum x (G.net.alg (rotate θ '' O)) ∧
      value G.vacuum x (G.net.alg (rotate θ '' O)) =
        value G.vacuum ((R θ).symm x) (G.net.alg O) := by
  have hg := h.unitary (R θ) (S.turn θ).vacuum
  have he := h.unitary_value (R θ) (S.turn θ).vacuum
  rw [(S.turn θ).image O hO, LinearIsometryEquiv.apply_symm_apply] at hg he
  exact ⟨hg,he⟩

theorem probe_face (hτ : τ ∈ Ioc (0:ℝ) 1) (hx : Probe S ρ τ x) (t θ : ℝ) :
    Regular G.vacuum x (G.net.alg (wedge t 0 θ)) := by
  have h := (S.turned (UniqueCFT.Cap.wedge_open t 0 0) θ
    (S.probe_wedge hτ (S.probe_turn hτ.1.le θ hx) t)).1
  rwa [wedge_rotate] at h

theorem power_turn (θ : ℝ) (hx : x ∈ (along T unit).generatorDomain) :
    power T unit ((R θ).symm x) = power T unit x := by
  have he (s : ℝ) : T.op (s • unit) ((R θ).symm x) = (R θ).symm (T.op (s • unit) x) := by
    apply (R θ).injective
    rw [(S.turn θ).translate, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply, rotate_smul, rotate_unit]
  have hy : (R θ).symm x ∈ (along T unit).generatorDomain := by
    have hd := hasDerivAt_energy (along T unit) hx
    have hl := ((R θ).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt 0 hd
    refine mem_generatorDomain_of_hasDerivAt _ (hl.congr_of_eventuallyEq ?_)
    exact .of_forall fun s => he s
  refine (power_derivative hy).unique ((power_derivative hx).congr_of_eventuallyEq ?_)
  exact .of_forall fun s => by
    dsimp only
    rw [he, LinearIsometryEquiv.inner_map_map]

include K

theorem face_pair (hτ : τ ∈ Ioc (0:ℝ) 1) (hx : Probe S ρ τ x) (t θ : ℝ) :
    face G x t θ + face G x t (θ+π) = t * power T unit x := by
  have hy := S.probe_turn hτ.1.le θ hx
  have h₁ := (S.turned (UniqueCFT.Cap.wedge_open t 0 0) θ (S.probe_wedge hτ hy t)).2
  have h₂ := (S.turned (UniqueCFT.Cap.wedge_open t 0 π) θ (S.opposite_value K hτ hy t).1).2
  rw [wedge_rotate] at h₁
  rw [opposite_rotate_wedge] at h₂
  have hd : x ∈ (along T unit).generatorDomain := by
    obtain ⟨A,_,rfl⟩ := hx
    exact S.heat_time hτ.1 _
  rw [face, face, h₁, h₂, S.wedge_pair_zero K hτ hy, S.power_turn θ hd]

omit K in
theorem face_lower (hτ : τ ∈ Ioc (0:ℝ) 1) (hx : Probe S ρ τ x) (ht : 0 < t)
    (hv : UniqueCFT.Entropy.Sector.Admits G x (vertical t)) :
    LowerSemicontinuous (face G x t) := by
  intro θ c hc
  let Q (n : ℕ) : Set (Set Point) := {W | IsOpen W ∧
    ∀ φ, |φ-θ| < 1/((n:ℝ)+1) → W ⊆ wedge t 0 φ}
  let O (n : ℕ) : Set Point := ⋃₀ Q n
  have ho (n : ℕ) : IsOpen (O n) := isOpen_sUnion fun _ h => h.1
  have hw := S.probe_face hτ hx t θ
  have hl (n : ℕ) : cone (vertical t) ⊆ O n :=
    subset_sUnion_of_mem ⟨isOpen_cone _, fun φ _ => vertical_wedge_le ht φ⟩
  have hi (n : ℕ) (φ : ℝ) (h : |φ-θ| < 1/((n:ℝ)+1)) : O n ⊆ wedge t 0 φ :=
    sUnion_subset fun _ hW => hW.2 φ h
  have hp (n : ℕ) : |θ-θ| < 1/((n:ℝ)+1) := by rw [sub_self, abs_zero]; positivity
  have hcover : LocalLower G.net (wedge t 0 θ) (fun n => G.net.alg (O n)) atTop := by
    intro p hp
    have hg := (UniqueCFT.Cap.wedge_graph_open t 0).mem_nhds (show (θ,p) ∈
      {z : ℝ × Point | z.2 ∈ wedge t 0 z.1} from hp)
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp hg
    obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp hA
    obtain ⟨W,hWB,hW,hpW⟩ := mem_nhds_iff.mp hB
    refine ⟨W, hW, hpW, ?_⟩
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hd] with n hn
    refine G.net.mono (subset_sUnion_of_mem ⟨hW, fun φ hφ q hq => ?_⟩)
    exact hAB (mk_mem_prod (hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hφ.trans hn)) (hWB hq))
  have hlim := Regular.tendsto_up hw hv (hcover.core (UniqueCFT.Cap.wedge_open t 0 θ))
    (.of_forall fun n => G.net.mono (hl n)) (.of_forall fun n => G.net.mono (hi n θ (hp n)))
  obtain ⟨n,hn⟩ := (hlim.eventually_const_lt hc).exists
  have hm := Regular.between hv hw (G.net.mono (hl n)) (G.net.mono (hi n θ (hp n)))
  filter_upwards [Metric.ball_mem_nhds θ (show (0:ℝ) < 1/((n:ℝ)+1) by positivity)] with φ hφ
  rw [Metric.mem_ball, Real.dist_eq] at hφ
  exact hn.trans_le (hm.mono (S.probe_face hτ hx t φ) (G.net.mono (hi n φ hφ)))

theorem face_mean (hτ : τ ∈ Ioc (0:ℝ) 1) (hx : Probe S ρ τ x) (ht : 0 < t)
    (hv : UniqueCFT.Entropy.Sector.Admits G x (vertical t)) :
    Integrable (face G x t) UniqueCFT.Geometry.Cone.turn ∧ mean (face G x t) = power T unit x / 2 * (t-0) := by
  let v := reading G x (vertical t)
  have hb (θ : ℝ) : v ≤ face G x t θ :=
    hv.mono (S.probe_face hτ hx t θ) (G.net.mono (vertical_wedge_le ht θ))
  have hu (θ : ℝ) : face G x t θ ≤ t * power T unit x - v := by
    linarith [S.face_pair K hτ hx t θ, hb (θ+π)]
  have hint : Integrable (face G x t) UniqueCFT.Geometry.Cone.turn := by
    refine Integrable.mono' (integrable_const (|v| + |t * power T unit x - v|))
      (S.face_lower hτ hx ht hv).measurable.aestronglyMeasurable (.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [hb θ, neg_abs_le v, abs_nonneg (t * power T unit x - v)]
    · linarith [hu θ, le_abs_self (t * power T unit x - v), abs_nonneg v]
  have hper : Function.Periodic (face G x t) (2*π) := by
    intro θ
    unfold face
    rw [UniqueCFT.Cap.wedge_periodic t 0 θ]
  have hj : Integrable (fun θ => face G x t (θ+π)) UniqueCFT.Geometry.Cone.turn := by
    have he : (fun θ => face G x t (θ+π)) = fun θ => t * power T unit x - face G x t θ :=
      funext fun θ => by linarith [S.face_pair K hτ hx t θ]
    rw [he]
    exact (integrable_const _).sub hint
  have hs : (∫ θ, face G x t (θ+π) ∂UniqueCFT.Geometry.Cone.turn) = ∫ θ, face G x t θ ∂UniqueCFT.Geometry.Cone.turn := by
    simpa only [sub_neg_eq_add] using UniqueCFT.Geometry.Cone.integral_shift hper (-π)
  have hh := integral_add hint hj
  simp only [S.face_pair K hτ hx t] at hh
  rw [UniqueCFT.Geometry.Cone.turn_integral_const, hs] at hh
  refine ⟨hint, ?_⟩
  unfold mean
  rw [div_eq_iff turn_pos.ne']
  linarith only [hh]

end Space
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
