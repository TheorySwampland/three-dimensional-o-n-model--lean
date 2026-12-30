module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.System
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An exact tensor of energy three at every conformal cluster law. Its
pairing with streams and separate windows is the word law without error.
The tensors of small width solve the law approximately, and the range of a
linear map from a space of finite dimension is closed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical hiding rotate
open NonGaussian MeasureTheory Filter QFTInfra.CFT
open QFTInfra.Foundation (Point Config)
open Critical.Interaction (Reconstructs Scales OrthogonalLaw)
open QFTInfra.Field.CorrelationFunction
open Stress (magneticExtension magneticExtension_spin Tensor strain)
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Stress.Shear.Net.Law
open Stress.Shear.Net.Window (raw)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Visible.Spin (Family)
open Stress.Insertion.Radial (Band UnitRadius flow spin)
open Stress.Insertion.Radial.Mirror (GapAbove gap_above)
open Equator.Rigid (normalizedKernel normalizedLaw line axialUnit axialUnit_limit normalized_scales
  normalized_regular)
open Equator.Rigid.Special
open Selection.Letter.Packet.Field.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut cut_norm)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity)
open scoped Topology RealInnerProductSpace

/-- Approximate solutions of finitely many unknowns give an exact one. -/
theorem exists_exact {E I K : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (φ : E →ₗ[ℝ] (I → ℝ)) {l : Filter K} [l.NeBot] {T : K → E} {b : I → ℝ}
    (h : ∀ i, Tendsto (fun k => φ (T k) i) l (𝓝 (b i))) : ∃ t, φ t = b := by
  have hc : IsClosed (LinearMap.range φ : Set (I → ℝ)) := Submodule.isClosed_of_finiteDimensional _
  exact hc.mem_of_tendsto (tendsto_pi_nhds.mpr h) (.of_forall fun k => LinearMap.mem_range_self φ (T k))

theorem exists_meshes {ν : Grid.Law} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
      Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q) := by
  obtain ⟨u,hu⟩ := (Uniqueness.realizes_iff hν hS hp).mp hQ
  refine ⟨u,hu.strict.tendsto_atTop,hu.limit.1.congr fun i => ?_⟩
  congr 1
  exact Subtype.ext (mesh_val (hu.pos i)).symm

variable {Q : FieldLaw 2} {Δ : ℝ}

/-- One configuration of windows and a stream, read at a small radius. -/
structure Trial where
  m : ℕ
  label : Fin m → Fin 2
  window : Fin m → RealTest
  velocity : Fin m → Point 2
  stream : Potential
  radius : Spacing
  steady : Steady window velocity stream
  small : radius.val ≤ 1
  clear : Clear (Block.mk m label window) stream radius

/-- The right side of the word law. -/
def Trial.value (μ : FieldLaw 2) (t : Trial) : ℝ :=
  -∑ k, ∫ ω, product₀ t.label (derived t.window t.velocity k) ω ∂μ.toMeasure

/-- The left side of the word law. -/
def Trial.pair (Q : FieldLaw 2) (Δ : ℝ) (t : Trial) (T : Family (space Q Δ)) : ℝ :=
  load Q Δ (Block.mk t.m t.label t.window) t.stream t.radius T

/-- The word law for a radial tensor. -/
def Solves (Q : FieldLaw 2) (Δ : ℝ) (T : Family (space Q Δ)) : Prop :=
  ∀ t : Trial, t.pair Q Δ T = t.value (normalizedLaw Q)

theorem solve {ν : Grid.Law} {S : LatticeFamily} {p : RealTest} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ) (hs : Scales Q Δ) :
    ∃ T ∈ tensors (magneticExtension (normalizedKernel Q)) Δ, Solves Q Δ T := by
  let G := magneticExtension (normalizedKernel Q)
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  obtain ⟨ho,N,J,hr⟩ := Interior.records hν hS hp hQ
  obtain ⟨_,hgrow⟩ := Equator.Rigid.Growth.of_twist hν Current.bounded_twist
  have hu := hgrow.unit hν hS hp hQ
  have hd := normalized_scales hs hu
  obtain ⟨q,hq,hg⟩ := Parity.gain hν
  have hg' : Stress.Insertion.Radial.Mirror.Gain (spin G) Δ q := (hg hS hp hQ hs).magnetic
    fun m l x _ => congrFun (magneticExtension_spin _ m l) x
  obtain ⟨τ,hτ,_,hgap⟩ := gap_above hc hb (s.finite 4)
  obtain ⟨n,hn,hl⟩ := exists_meshes hν hS hp hQ
  have hv : Vanishing fun i => mesh (n i) := Response.mesh_vanishing.comp hn
  have hl' := axialUnit_limit hν hS hp hv hl hu
  obtain ⟨k,hk,D,α,κ,A,hparam,hA,hmove⟩ := exists_moves hν
  let W := Grid.Window.standard k hk
  let Y := Grid.heights k D
  have hk₁ : (1:ℝ) ≤ k := (by norm_num : (1:ℝ) ≤ 4).trans hk
  have hA₀ : 0 ≤ A := zero_le_one.trans hA.le
  choose c hconv using fun a : Spacing => conversion_limit hν hS hp hn hl hu Δ a
  let X (a : Spacing) : Family (Ambient Q) := fun i j =>
    Report.tensor (normalizedLaw Q) (Limit.window W (c a)) Y k hk₁ (depth A a.val) Δ a 0 i j
  let one : Spacing := ⟨1,one_pos⟩
  let V (ε : ℝ) : Family (space Q Δ) := if h : 0 < ε then
    fun i j => cut hc hb 3 (Interior.read s one (X ⟨ε,h⟩ i j)) else 0
  -- the facts at one small width
  have facts : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a : Spacing, a.val = ε → 1 ≤ depth A ε ∧
      ∀ r : Spacing, 203*ε*depth A ε ≤ r.val → SpinTwo G Δ fun i j => Interior.read s r (X a i j) := by
    filter_upwards [Response.Coarse.depth_large hA₀] with ε h₁ a ha
    subst ha
    refine ⟨h₁,fun r hr' => ?_⟩
    obtain ⟨hf,ht⟩ := Report.field (Limit.window W (c a)) Y k hk₁ a 0 h₁ s.regular hr hd
    exact read_spinTwo s hr ho (fun i j => localSpace_mono _ _ hr' (hf i j))
      (Report.symmetric _ _ _ _ _ _ _ _ _) ht (Report.tensor_turn s hr hd _ Y k hk₁ h₁ a)
      (Report.tensor_color s hr hd ho _ Y k hk₁ h₁ a)
  have hwidth := (Response.Coarse.width_tends A).const_mul 203
  rw [mul_zero] at hwidth
  have hmem : ∀ᶠ ε : ℝ in 𝓝[>] 0, V ε ∈ tensors G Δ := by
    filter_upwards [facts,hwidth.eventually_le_const one_pos,self_mem_nhdsWithin] with ε h₁ h₂ hε
    have hε' : 0 < ε := hε
    change (if h : 0 < ε then _ else _) ∈ _
    rw [dite_eq_left hε']
    exact low_mem hc hb (s.finite 3) hg' hq ((h₁ ⟨ε,hε'⟩ rfl).2 one (by rw [mul_assoc]; exact h₂))
  classical
  let T (ε : ℝ) : tensors G Δ :=
    if h : V ε ∈ tensors G Δ then ⟨V ε,h⟩ else 0
  have hT : ∀ᶠ ε : ℝ in 𝓝[>] 0, (T ε).val = V ε := hmem.mono fun ε h => by
    change (dite _ _ _ : tensors G Δ).val = _
    rw [dite_eq_left h]
  let φ : tensors G Δ →ₗ[ℝ] (Trial → ℝ) :=
    { toFun := fun T t => t.pair Q Δ T.val
      map_add' := fun T U => funext fun t => load_add s t.clear T.val U.val
      map_smul' := fun r T => funext fun t => load_smul s t.clear r T.val }
  have _ := tensors_finite (s.finite 3)
  suffices h : ∀ t : Trial, Tendsto (fun ε => φ (T ε) t) (𝓝[>] 0) (𝓝 (t.value (normalizedLaw Q))) by
    obtain ⟨T,hT⟩ := exists_exact φ h
    exact ⟨T.val,T.property,fun t => congrFun hT t⟩
  intro t
  let a₀ : Block := ⟨t.m,t.label,t.window⟩
  let r := t.radius
  have hr₀ : 0 < r.val := r.property
  obtain ⟨δ,B,hδ,hB,htest⟩ := tested hν hS hk hparam hA hmove hn hl'
    (unit_bound hν hS hp hn hl hu) t.label t.steady
  let E := Grid.entryPrice W k 2
  have hE : 0 < E := Grid.entryPrice_pos W hk 2
  let F := ‖raw s.regular.products a₀‖
  let K := cost t.stream * ((203/r.val)^(3+τ) * (2*E) * F)
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0, |φ (T ε) t - t.value (normalizedLaw Q)| ≤
      B * ε^δ + |K| * (ε^τ * depth A ε^(27+τ)) := by
    filter_upwards [facts,hT,htest,(hwidth.eventually_le_const hr₀),self_mem_nhdsWithin] with ε h₁ h₂ h₃ h₄ hε
    have hε' : 0 < ε := hε
    let a : Spacing := ⟨ε,hε'⟩
    obtain ⟨hM,hspin⟩ := h₁ a rfl
    have hM₀ : 0 < depth A ε := zero_lt_one.trans_le hM
    have hfit : 203*ε*depth A ε ≤ r.val := by rw [mul_assoc]; exact h₄
    let v : Family (space Q Δ) := fun i j => Interior.read s r (X a i j)
    have hloc (r : Spacing) (hr' : 203*ε*depth A ε ≤ r.val) (i j : Fin 3) : X a i j ∈ interior Q 0 r :=
      localSpace_mono _ _ hr' ((Report.field (Limit.window W (c a)) Y k hk₁ a 0 hM s.regular hr hd).1 i j)
    have hunit : UnitRadius r.val := ⟨hr₀,t.small⟩
    have hlow := low_mem hc hb (s.finite 3) hg' hq (hspin r hfit)
    have hV : V ε = r.val^3 • fun i j => cut hc hb 3 (v i j) := by
      change (if h : 0 < ε then _ else _) = _
      rw [dite_eq_left hε']
      funext i j
      have h := Interior.read_nested s one (r := r) (t := r) (one_mul r.val).symm t.small ⟨_,hloc r hfit i j⟩
      rw [← Interior.read_ball s r ⟨_,hloc r hfit i j⟩] at h
      rw [h,cut_flow hc hb hunit]
      refine ((hlow.2 i j).1 r.val hunit).trans ?_
      rw [Real.rpow_ofNat]
      rfl
    have hsum : r.val^3 • v = V ε + r.val^3 • fun i j => v i j - cut hc hb 3 (v i j) := by
      rw [hV]
      funext i j
      change r.val^3 • v i j = r.val^3 • _ + r.val^3 • _
      rw [← smul_add,add_sub_cancel]
    have h₅ := h₃ a _ rfl (reads W Y k hk₁ hν hS hn hl'
      (normalized_regular hν hS hp hQ hu).1 hr hd (hconv a) hk hM)
    rw [windowDefect,tensor_work s hr hd (Limit.window W (c a)) Y k hk₁ hM a (b := a₀) t.clear hfit] at h₅
    change |load Q Δ a₀ t.stream r (r.val^3 • v) + _| ≤ _ at h₅
    rw [hsum,load_add s t.clear] at h₅
    have hφ : φ (T ε) t = load Q Δ a₀ t.stream r (V ε) := congrArg (load Q Δ a₀ t.stream r) h₂
    have hval : t.value (normalizedLaw Q) = -∑ k, ∫ ω, product₀ t.label (derived t.window t.velocity k) ω
      ∂(normalizedLaw Q).toMeasure := rfl
    -- the high part
    let b : Spacing := ⟨203*ε*depth A ε,mul_pos (by positivity) hM₀⟩
    let w : Spacing := ⟨b.val/r.val,div_pos b.property hr₀⟩
    have hw₁ : w.val ≤ 1 := (div_le_one hr₀).mpr hfit
    have hhigh (i j : Fin 3) : ‖v i j - cut hc hb 3 (v i j)‖ ≤
        w.val^(3+τ) * (2 * (E * ε⁻¹^3 * depth A ε^24)) := by
      have h := Interior.read_nested s r (r := b) (t := w) (mul_div_cancel₀ _ hr₀.ne').symm hw₁
        ⟨_,hloc b le_rfl i j⟩
      change ‖Interior.read s r (X a i j) - cut hc hb 3 (Interior.read s r (X a i j))‖ ≤ _
      rw [h]
      refine (flow_tail hc hb hτ hgap ⟨w.property,hw₁⟩ _).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((inward_norm s 0 b _).trans ?_)
        zero_le_two) (Real.rpow_nonneg w.property.le _)
      exact Report.Mesh.tensor_bound s hr hd W Y k hk₁ hν hS hn hl' (hconv a) hk hM i j
    have h₆ := load_bound s t.clear (V := r.val^3 • fun i j => v i j - cut hc hb 3 (v i j))
      (B := r.val^3 * (w.val^(3+τ) * (2 * (E * ε⁻¹^3 * depth A ε^24)))) fun i j => by
        rw [Pi.smul_apply,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hhigh i j) (by positivity)
    have h₇ : cost t.stream * ((r.val^3)⁻¹ * (r.val^3 * (w.val^(3+τ) *
        (2 * (E * ε⁻¹^3 * depth A ε^24))) * F)) = K * (ε^τ * depth A ε^(27+τ)) := by
      have e₁ : w.val^(3+τ) = (203/r.val)^(3+τ) * (ε^(3+τ) * depth A ε^(3+τ)) := by
        change (203*ε*depth A ε/r.val)^(3+τ) = _
        rw [← Real.mul_rpow hε'.le hM₀.le,← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        ring
      have e₂ : ε^(3+τ) * ε⁻¹^3 = ε^τ := by
        rw [Real.rpow_add hε',Real.rpow_ofNat]
        field_simp
      have e₃ : depth A ε^(3+τ) * depth A ε^24 = depth A ε^(27+τ) := by
        rw [← Real.rpow_natCast (depth A ε) 24,← Real.rpow_add hM₀]
        congr 1
        push_cast
        ring
      rw [e₁,← e₂,← e₃]
      unfold K
      field_simp
    rw [hφ,hval,sub_neg_eq_add]
    have h₈ : load Q Δ a₀ t.stream r (V ε) + ∑ k, ∫ ω, product₀ t.label (derived t.window t.velocity k) ω
        ∂(normalizedLaw Q).toMeasure =
        (load Q Δ a₀ t.stream r (V ε) + load Q Δ a₀ t.stream r (r.val^3 • fun i j => v i j - cut hc hb 3 (v i j)) +
          ∑ k, ∫ ω, product₀ t.label (derived t.window t.velocity k) ω ∂(normalizedLaw Q).toMeasure) -
        load Q Δ a₀ t.stream r (r.val^3 • fun i j => v i j - cut hc hb 3 (v i j)) := by ring
    rw [h₈]
    refine (abs_sub _ _).trans (add_le_add h₅ (h₆.trans (h₇.le.trans ?_)))
    exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
  have hz : Tendsto (fun ε : ℝ => B * ε^δ + |K| * (ε^τ * depth A ε^(27+τ))) (𝓝[>] 0) (𝓝 0) := by
    have h₁ := (Response.Coarse.tendsto_spacing.rpow_const (Or.inr hδ.le)).const_mul B
    rw [Real.zero_rpow hδ.ne',mul_zero] at h₁
    have h₂ : Tendsto (fun ε : ℝ => ε^τ * depth A ε^(27+τ)) (𝓝[>] 0) (𝓝 0) := by
      have h := Response.Coarse.tendsto_spacing.rpow_const (Or.inr (half_pos hτ).le)
      rw [Real.zero_rpow (half_pos hτ).ne'] at h
      refine squeeze_zero' ?_ (Response.Coarse.absorb hτ A (27+τ)) h
      filter_upwards [Response.Coarse.depth_large hA₀,self_mem_nhdsWithin] with ε h₁ h₂
      have : 0 < ε := h₂
      have : 0 < depth A ε := zero_lt_one.trans_le h₁
      positivity
    simpa only [mul_zero,add_zero] using h₁.add (h₂.const_mul |K|)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) hbound hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
