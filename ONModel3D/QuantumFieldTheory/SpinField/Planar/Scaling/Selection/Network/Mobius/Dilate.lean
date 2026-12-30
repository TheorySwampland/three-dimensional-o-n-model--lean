module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Prices are invariant under dilations when the cluster law is conformal.
A dilation is a change of the lattice spacing together with a constant
change of the field unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric MvPolynomial
open Critical.Interaction (UnitTwoPoint)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg prediction_smul
  prediction_add_le)
open Equator.Rigid (axialUnit axialUnit_kernel normalizedKernel Growth)
open scoped Topology

namespace Table

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {ρ M R c Δ : ℝ} {S T : Table} {U : Set (Point 2)}

theorem sample_scale {z : ℝ} {π : Point 2 → Site} (c : ℝ) (f : Point 2 → Point 2) (T : Table) :
    sample z π (push f (fun _ => c) T) = sample (c*z) (π ∘ f) T := by
  funext σ
  have h : (eval fun v : Fin 2 × Point 2 => z * (σ (π v.2)).val v.1).comp
      (push f fun _ => c : Table →ₐ[ℝ] Table).toRingHom =
      eval fun v : Fin 2 × Point 2 => c * z * (σ (π (f v.2))).val v.1 := by
    refine ringHom_ext (fun a => ?_) fun v => ?_
    · have h : push f (fun _ => c) (C a) = (C a : Table) := by rw [algHom_C]; rfl
      exact (congrArg _ h).trans ((eval_C a).trans (eval_C a).symm)
    · change eval _ (push f (fun _ => c) (X v)) = _
      rw [push_X,map_mul,eval_C,eval_X,eval_X,mul_assoc]
  exact RingHom.congr_fun h T

/-- The unit of the field may be replaced by an asymptotically equal one. -/
theorem unit_change (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν F p) (hρ : 0 < ρ) (hT : T ∈ Clean (ball 0 ρ))
    (m : Mesh ν F p Q ρ) {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 1)) :
    Tendsto (fun i => prediction (sample (κ i * (axialUnit hν (m.spacing i)).val) (m.site i) T -
      m.read hν T i) (m.radius i)) atTop (𝓝 0) := by
  have hz (n : ℕ) : prediction (0 : Observable) n = 0 := by
    have := prediction_smul 0 (0 : Observable) n
    simpa only [zero_smul,abs_zero,zero_mul] using this
  refine clean_induction (p := fun T => Tendsto (fun i => prediction
    (sample (κ i * (axialUnit hν (m.spacing i)).val) (m.site i) T - m.read hν T i)
      (m.radius i)) atTop (𝓝 0)) hT (fun s hs hi => ?_) ?_ (fun S T h₁ h₂ => ?_) (fun a T h => ?_)
  · obtain ⟨M,hM⟩ := priced hν hS hp hQ hρ (clean_word hs hi)
    have he (i) : sample (κ i * (axialUnit hν (m.spacing i)).val) (m.site i) (word s) -
        m.read hν (word s) i = (κ i^s.card - 1) • m.read hν (word s) i := by
      funext σ
      change sample _ _ _ σ - sample _ _ _ σ = _ * sample _ _ _ σ
      rw [sample_word,sample_word]
      simp only [mul_assoc]
      rw [Finset.prod_mul_distrib,Finset.prod_const,sub_mul,one_mul]
    simp only [he,prediction_smul]
    have hk : Tendsto (fun i => |κ i^s.card - 1| * (M+1)) atTop (𝓝 0) := by
      have h := (((hκ.pow s.card).sub_const 1).abs).mul_const (M+1)
      simpa only [one_pow,sub_self,abs_zero,zero_mul] using h
    refine squeeze_zero' (.of_forall fun i => mul_nonneg (abs_nonneg _) (prediction_nonneg _ _)) ?_ hk
    filter_upwards [hM m 1 one_pos] with i hi
    exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  · simp only [Mesh.read,sample_zero,sub_self,hz]
    exact tendsto_const_nhds
  · have h := h₁.add h₂
    rw [add_zero] at h
    refine squeeze_zero (fun i => prediction_nonneg _ _) (fun i => ?_) h
    rw [Mesh.read,sample_add,sample_add,add_sub_add_comm]
    exact prediction_add_le ((sample_bounded _ _ S).sub (sample_bounded _ _ S))
      ((sample_bounded _ _ T).sub (sample_bounded _ _ T)) _
  · have h' := h.const_mul |a|
    rw [mul_zero] at h'
    refine h'.congr fun i => ?_
    have hr : m.read hν (a • T) i = a • m.read hν T i := sample_smul a T
    rw [sample_smul,hr,← smul_sub,prediction_smul]

/-- The dilation of a primary field of dimension `Δ`. -/
def stretch (Δ c : ℝ) : Table →ₐ[ℝ] Table := push (fun x => c • x) fun _ => c^Δ

theorem dilate_law_of_fixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hw : ∀ t, Equator.Orbit.timeAct p t Q = Q) {a : ℕ → Spacing}
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν F (probeUnit ν F p) (a i)) atTop (𝓝 Q))
    (r : Spacing) :
    Tendsto (fun i => law ν F (probeUnit ν F p) (Dilation.mesh r (a i))) atTop (𝓝 Q) := by
  have h := (Equator.Orbit.fixed_mesh hν hS hp ha hl r).1
  have he : Equator.Orbit.act p r Q = Q := by
    have ht := hw (-Real.log r.val)
    rwa [Equator.Orbit.timeAct,Selection.Speed.spacing_neg_log] at ht
  rwa [he] at h

theorem dilate_unit_of_fixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hw : ∀ t, Equator.Orbit.timeAct p t Q = Q) (hQ : Q ∈ clusterLaws ν F p)
    (hU : UnitTwoPoint (normalizedKernel Q) Δ)
    {a : ℕ → Spacing} (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν F (probeUnit ν F p) (a i)) atTop (𝓝 Q)) (hc : 0 < c) :
    Tendsto (fun i => c^Δ * (axialUnit hν (a i)).val /
      (axialUnit hν (Dilation.mesh ⟨c⁻¹,inv_pos.mpr hc⟩ (a i))).val) atTop (𝓝 1) := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hunit := hg.unit hν hS hp hQ
  let r : Spacing := ⟨c⁻¹,inv_pos.mpr hc⟩
  let e : Point 2 := Pi.single 0 1
  let x : Config 2 2 := ![e,0]
  have hr : radius e = 1 := by simp [e,radius,Fin.sum_univ_three]
  have he : e ≠ 0 := fun h => by
    have := congrFun h 0
    simp [e] at this
  have hx : Function.Injective x := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [x]
  have hx' : Function.Injective (c • x) := fun i j h => hx (smul_right_injective _ hc.ne' h)
  let y (i : ℕ) : Fin 2 → Site := Collision.cell (a i) ∘ (c • x)
  have hy : Tendsto (fun i => position (a i) ∘ y i) atTop (𝓝 (c • x)) :=
    Equator.Magnetic.rounded_limit ha (Y := fun _ => c • x) tendsto_const_nhds
  have hy' : Tendsto (fun i => position (Dilation.mesh r (a i)) ∘ y i) atTop (𝓝 x) := by
    have := hy.const_smul c⁻¹
    rw [inv_smul_smul₀ hc.ne'] at this
    refine this.congr fun i => ?_
    funext j k
    simp only [Pi.smul_apply,smul_eq_mul,position,Function.comp_apply]
    exact (mul_assoc _ _ _).symm
  have hb : Vanishing fun i => Dilation.mesh r (a i) := by
    have := ha.const_mul c⁻¹
    rwa [mul_zero] at this
  have h₁ : Tendsto (fun i => (axialUnit hν (a i)).val^2 * spinMoment ν ![0,0] (y i)) atTop
      (𝓝 (normalizedKernel Q 2 ![0,0] (c • x))) :=
    axialUnit_kernel hν hS hp ha hl hunit ![0,0] hx' hy
  have h₂ : Tendsto (fun i => (axialUnit hν (Dilation.mesh r (a i))).val^2 *
      spinMoment ν ![0,0] (y i)) atTop (𝓝 (normalizedKernel Q 2 ![0,0] x)) :=
    axialUnit_kernel hν hS hp hb (dilate_law_of_fixed hν hS hp hw ha hl r) hunit ![0,0] hx hy'
  have hk₁ : normalizedKernel Q 2 ![0,0] (c • x) = c^(-2*Δ) := by
    have hh : c • x = ![c • e,0] := by
      funext i
      fin_cases i <;> simp [x]
    rw [hh,hU 0 0 _ _ (smul_ne_zero hc.ne' he),ite_eq_left rfl,sub_zero]
    change radius (c • e)^(-2*Δ) = _
    rw [Stress.Geometry.radius_smul hc.le,hr,mul_one]
  have hk₂ : normalizedKernel Q 2 ![0,0] x = 1 := by
    rw [hU 0 0 _ _ he,ite_eq_left rfl,sub_zero]
    change radius e^(-2*Δ) = 1
    rw [hr,Real.one_rpow]
  rw [hk₁] at h₁
  rw [hk₂] at h₂
  have h := (h₁.div h₂ one_ne_zero).const_mul (c^(2*Δ))
  rw [div_one,← Real.rpow_add hc,show 2*Δ + -2*Δ = 0 by ring,Real.rpow_zero] at h
  have hs := h.sqrt
  rw [Real.sqrt_one] at hs
  refine hs.congr' ?_
  filter_upwards [h₂.eventually_ne one_ne_zero] with i hi
  have hz := (axialUnit hν (a i)).property
  have hz' := (axialUnit hν (Dilation.mesh r (a i))).property
  have hm := right_ne_zero_of_mul hi
  have hd : 0 < c^Δ := Real.rpow_pos_of_pos hc _
  have hq : c^(2*Δ) * ((axialUnit hν (a i)).val^2 * spinMoment ν ![0,0] (y i) /
      ((axialUnit hν (Dilation.mesh r (a i))).val^2 * spinMoment ν ![0,0] (y i))) =
      (c^Δ * (axialUnit hν (a i)).val / (axialUnit hν (Dilation.mesh r (a i))).val)^2 := by
    rw [mul_div_mul_right _ _ hm,mul_comm 2 Δ,Real.rpow_mul hc.le,Real.rpow_two]
    field_simp
  exact (congrArg Real.sqrt hq).trans (Real.sqrt_sq (div_nonneg
    (mul_nonneg hd.le (Set.mem_Ioi.mp hz).le) (Set.mem_Ioi.mp hz').le))

theorem Priced.stretch_of_fixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hw : ∀ t, Equator.Orbit.timeAct p t Q = Q) (hQ : Q ∈ clusterLaws ν F p)
    (hU : UnitTwoPoint (normalizedKernel Q) Δ)
    (hρ : 0 < ρ) (hc : 0 < c) (hT : T ∈ Clean (ball 0 ρ)) (h : Priced hν F p Q T ρ M) :
    Priced hν F p Q (stretch Δ c T) (c*ρ) M := by
  intro m ε hε
  let r : Spacing := ⟨c⁻¹,inv_pos.mpr hc⟩
  let m' : Mesh ν F p Q ρ :=
    { spacing := fun i => Dilation.mesh r (m.spacing i)
      radius := m.radius
      site := fun i y => m.site i (c • y)
      vanishing := by
        have := m.vanishing.const_mul c⁻¹
        rwa [mul_zero] at this
      law := dilate_law_of_fixed hν hS hp hw m.vanishing m.law r
      scale := by
        have := m.scale.const_mul c⁻¹
        rw [inv_mul_cancel_left₀ hc.ne'] at this
        exact this.congr fun i => (mul_assoc _ _ _).symm
      tracks := fun y _ => by
        have := (m.tracks (c • y) (Set.mem_univ _)).const_smul c⁻¹
        rw [inv_smul_smul₀ hc.ne'] at this
        refine this.congr fun i => ?_
        funext j
        simp only [Pi.smul_apply,smul_eq_mul,position]
        exact (mul_assoc _ _ _).symm }
  have hu := unit_change hν hS hp hQ hρ hT m' (dilate_unit_of_fixed hν hS hp hw hQ hU m.vanishing m.law hc)
  filter_upwards [h m' (ε/2) (half_pos hε),hu.eventually_le_const (half_pos hε)] with i h₁ h₂
  have hz : (axialUnit hν (m'.spacing i)).val ≠ 0 := (axialUnit hν (m'.spacing i)).property.ne'
  have he : m.read hν (Table.stretch Δ c T) i = m'.read hν T i +
      (sample (c^Δ * (axialUnit hν (m.spacing i)).val / (axialUnit hν (m'.spacing i)).val *
        (axialUnit hν (m'.spacing i)).val) (m'.site i) T - m'.read hν T i) := by
    rw [add_sub_cancel,div_mul_cancel₀ _ hz]
    exact sample_scale _ _ T
  rw [he]
  refine (prediction_add_le (sample_bounded _ _ T)
    ((sample_bounded _ _ T).sub (sample_bounded _ _ T)) _).trans ?_
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem dilate_law (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν F p) (hQ : Q ∈ clusterLaws ν F p) {a : ℕ → Spacing}
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν F (probeUnit ν F p) (a i)) atTop (𝓝 Q))
    (r : Spacing) :
    Tendsto (fun i => law ν F (probeUnit ν F p) (Dilation.mesh r (a i))) atTop (𝓝 Q) :=
  dilate_law_of_fixed hν hS hp (hw.fixed hν hS hp hQ) ha hl r

theorem dilate_unit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν F p) (hQ : Q ∈ clusterLaws ν F p)
    (hU : UnitTwoPoint (normalizedKernel Q) Δ)
    {a : ℕ → Spacing} (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν F (probeUnit ν F p) (a i)) atTop (𝓝 Q)) (hc : 0 < c) :
    Tendsto (fun i => c^Δ * (axialUnit hν (a i)).val /
      (axialUnit hν (Dilation.mesh ⟨c⁻¹,inv_pos.mpr hc⟩ (a i))).val) atTop (𝓝 1) :=
  dilate_unit_of_fixed hν hS hp (hw.fixed hν hS hp hQ) hQ hU ha hl hc

theorem Priced.stretch (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν F p) (hQ : Q ∈ clusterLaws ν F p)
    (hU : UnitTwoPoint (normalizedKernel Q) Δ)
    (hρ : 0 < ρ) (hc : 0 < c) (hT : T ∈ Clean (ball 0 ρ)) (h : Priced hν F p Q T ρ M) :
    Priced hν F p Q (stretch Δ c T) (c*ρ) M :=
  Priced.stretch_of_fixed hν hS hp (hw.fixed hν hS hp hQ) hQ hU hρ hc hT h

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
