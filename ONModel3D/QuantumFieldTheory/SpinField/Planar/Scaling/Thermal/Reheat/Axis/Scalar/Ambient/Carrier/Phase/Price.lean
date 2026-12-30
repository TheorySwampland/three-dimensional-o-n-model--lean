module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Phase.Exponent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Price
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Twin

/-! Control the cost of a thermal stress estimate and its reflected partner in each local algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Phase

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Rotation (Plane)
open Surface.Lift (Cut)
open Equator.Loop.Time.Light.Plane (rectangle)
open Equator.Rigid.Special.Axis.Probe (Traces)
open Equator.Rigid.Special.Axis.Divergence.Local (products Dominated near)
open Equator.Rigid.Special.Axis.Divergence.Slice
  (turn spot plan_price complexify complexify_ae Tested tuples bulk waste)
open Equator.Rigid.Special.Axis.Divergence.Field
  (entry cap combined spot_le Covariant timeFlip timeSign complexify_mirror)
open Equator.Rigid.Special.Pair.Physical (localWindow)
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law
open Stress.Shear.Net (Space)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Selection.Letter.Packet.Field.Annulus (move)
open scoped Topology InnerProductSpace ComplexConjugate

variable {S : LatticeFamily} {Q : FieldLaw 2} {M₀ : MomentFamily 2} {hm : RepresentsMoments Q M₀}
    {T : Traces hm} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {B : Cut → E →L[ℂ] E}
    {J : Lp ℂ 2 Q.toMeasure →L[ℂ] E}
    {hS : IsRawField S} {hQ : Q ∈ family S}
    (r : Represents hS hQ T C Ω B J)

theorem flip_covariant (hS : IsRawField S) (hQ : Q ∈ family S)
    {F : Point 2 → Fin 3 → Fin 3 → Space Q} (hF : Covariant Q F)
    (x : Point 2) (hx : x = Pi.single 0 (x 0)) (i j : Fin 3) :
    flip hS hQ (x 0) (complexify Q (F x i j)) =
      ((timeSign i * timeSign j : ℝ) : ℂ) • complexify Q (F x i j) := by
  let b := x 0
  have hT := turn_preserving hS hQ b
  have hθ : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure := mirror_preserving hS hQ
  have hm := hF.moves (Pi.single 0 (2*b))
  let Y := F x i j
  have hr : Lp.compMeasurePreservingₗᵢ ℝ (turn b) hT Y = (timeSign i * timeSign j) • Y := by
    have h₁ : Lp.compMeasurePreservingₗᵢ ℝ (turn b) hT Y =
        Lp.compMeasurePreservingₗᵢ ℝ (move (Pi.single 0 (2*b))) hm
          (Lp.compMeasurePreservingₗᵢ ℝ zeroMirror hθ Y) := by
      apply Lp.ext
      refine (Lp.coeFn_compMeasurePreserving Y hT).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ hm).symm
      exact (hm.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving Y hθ)).symm
    have h₂ : Pi.single 0 (2*b) + timeFlip.mulVec x = x := by
      have h₃ : x 1 = 0 := by rw [hx]; simp
      have h₄ : x 2 = 0 := by rw [hx]; simp
      funext i
      rw [Pi.add_apply,timeFlip,Matrix.mulVec_diagonal]
      fin_cases i <;> simp [b,h₃,h₄]
      ring
    rw [h₁,hF.flip hθ x i j,map_smul,hF.move,h₂]
  have h₂ : Lp.compMeasurePreservingₗᵢ ℂ (turn b) hT (complexify Q Y) =
      ((timeSign i * timeSign j : ℝ) : ℂ) • complexify Q Y := by
    rw [complexify_mirror hT Y,hr,map_smul]
    exact (Complex.coe_smul _ _).symm
  apply Lp.ext
  change ⇑((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp (Lp.compMeasurePreservingₗᵢ ℂ (turn b) hT (complexify Q Y))) =ᵐ[_] _
  rw [h₂]
  filter_upwards [ContinuousLinearMap.coeFn_compLp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    (((timeSign i * timeSign j : ℝ) : ℂ) • complexify Q Y),
    Lp.coeFn_smul ((timeSign i * timeSign j : ℝ) : ℂ) (complexify Q Y),complexify_ae Y] with w h₃ h₄ h₅
  rw [h₃,h₄,Pi.smul_apply,h₅]
  change conj (((timeSign i * timeSign j : ℝ) : ℂ) * (Y w : ℂ)) = _
  rw [map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
  rfl

include r

theorem pairMap_norm (b : ℝ) : ‖pairMap hS hQ J b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X => ?_
  rw [one_mul]
  have hs (Y : Lp ℂ 2 Q.toMeasure) : ‖J Y‖ ≤ ‖Y‖ := by
    simpa only [one_mul] using J.le_of_opNorm_le r.norm Y
  refine max_le (hs X) ((hs _).trans_eq ?_)
  let Y := Lp.compMeasurePreservingₗᵢ ℂ (turn b) (turn_preserving hS hQ b) X
  have h₁ : ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp Y‖ = ‖Y‖ := by
    have hc := ContinuousLinearMap.coeFn_compLp (Complex.conjCLE : ℂ →L[ℝ] ℂ) Y
    rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae hc]
    congr 1
    exact eLpNorm_congr_norm_ae ((Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable Y)) (Lp.aestronglyMeasurable Y) (.of_forall fun w => Complex.norm_conj _)
  exact h₁.trans (LinearIsometry.norm_map _ X)

theorem near_hull {γ c U : ℝ} (hg : Growth γ c U) (hγ : 0 < γ) (hc₀ : 0 < c) (hU : 0 < U)
    {N : VonNeumannAlgebra E} {d e : ℂ} (hN : ∀ k : Cut, k.d = d → k.e = e → B k ∈ N)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ)) {M : ℝ} (hM : 1 ≤ M) (ε : Spacing)
    (x : Point 2) (i j : Fin 3) (hx : 203*ε.val*M ≤ x 0) {η : ℝ} (hη : 0 < η)
    (hin : ∀ y : Plane, ‖y - spot x‖ < 203*ε.val*M + η → Equator.Rigid.Special.Axis.Divergence.Slice.chart y ∈ rectangle d e)
    {R : ℝ} (hR : 1 ≤ R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y, Dominated (products C Ω N (x 0))
        (Equator.Rigid.Special.Axis.Divergence.Field.weight W k M R ε) y ∧
      ‖pair hS hQ J (x 0) (complexify Q (entry Q W H k hk M ε x i j)) - y‖ ≤
        Equator.Rigid.Special.Axis.Divergence.Field.excess W k M R ε + δ := by
  have hε : 0 < ε.val := ε.property
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hreg := Reheat.family_regularLaw hS hQ
  have hc := Signal.rate_pos (cap W k)
  have hB : 1 ≤ max 2 (cap W k) := one_le_two.trans (le_max_left ..)
  have hdes := Entry.design hS hg hγ hc₀ hU hQ W H k hk hM ε x
  have hval := hdes.affine_bound (C := 2) two_pos.le (Grid.entry_bound i j)
  have hint : 0 ≤ Sensor.intensity k ε := Sensor.intensity_nonneg k ε
  have hint' : 0 < Sensor.intensity k ε := by
    have : 0 < (k:ℝ) := zero_lt_one.trans_le hk
    unfold Sensor.intensity
    positivity
  let I := Grid.Net.Index k M
  have hdim := Grid.dimension_pos I
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hbulk : 0 < bulk I (Signal.rate (cap W k)) (max 2 (cap W k)) R := by
    have := Posterior.mixedCost_pos hc hB
    unfold bulk
    positivity
  have htup : 0 < tuples I M 360 := by unfold tuples; positivity
  have hlay := layerCost_nonneg I hc hB hM₀.le (by norm_num : (0:ℝ) ≤ 360)
  have hwaste : 0 ≤ waste I (Signal.rate (cap W k)) (max 2 (cap W k)) := by
    have h₁ := Posterior.mixedCost_pos hc hB
    have h₂ := Grid.noiseMoment_nonneg
    unfold waste
    positivity
  have hw : 0 < Equator.Rigid.Special.Axis.Divergence.Field.weight W k M R ε := by
    unfold Equator.Rigid.Special.Axis.Divergence.Field.weight; positivity
  have hex : 0 ≤ Equator.Rigid.Special.Axis.Divergence.Field.excess W k M R ε := by
    unfold Equator.Rigid.Special.Axis.Divergence.Field.excess; positivity
  refine Equator.Rigid.Special.Axis.Divergence.Local.near ?_ hw hex hδ fun l m hm => ?_
  · exact ⟨_,0,Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,rfl⟩
  have hm₀ : 0 ≤ m := (abs_nonneg _).trans (hm _ ⟨0,Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,
    fun i => i.elim0,rfl⟩)
  let L := l.comp (pairMap hS hQ J (x 0))
  have hL : ‖L‖ ≤ ‖l‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (pairMap_norm r _))
  have htest (s : Grid.Net.Public H) :
      Tested (Sensor.table (localWindow W Q ε.val) H k hk M 3 ε x s) Q L m := by
    intro θ α v hv'
    let D := Sensor.table (localWindow W Q ε.val) H k hk M 3 ε x s
    let F : SpinTest 2 := ∑ u, θ u • D.signal u
    let K := ⋃ u, tsupport ⇑(D.signal u)
    have hsig (u : I × Fin 2) := hdes.supported s u
    have hK : IsCompact K := isCompact_iUnion fun u => (hsig u).1
    have hFK : Function.support ⇑F ⊆ K := by
      intro y hy
      by_contra hn₀
      refine hy ?_
      have h₀ (u : I × Fin 2) : D.signal u y = 0 := by
        by_contra h
        exact hn₀ (Set.mem_iUnion.mpr ⟨u,subset_tsupport _ h⟩)
      change (∑ u, θ u • D.signal u : SpinTest 2) y = 0
      rw [sum_apply]
      exact Finset.sum_eq_zero fun u _ => by rw [smul_apply,h₀,smul_zero]
    have hF : HasCompactSupport ⇑F := .of_support_subset_isCompact hK hFK
    have hFK' : tsupport ⇑F ⊆ K := closure_minimal hFK hK.isClosed
    have hX : ⇑v =ᵐ[Q.toMeasure] fun w => Complex.exp (Complex.I * (α + w F : ℝ)) := by
      filter_upwards [hv'] with w hw'
      rw [hw',combined M H _ k hk ε x s θ w]
    refine exponent r hN hF (b := x 0)
      ((by positivity : 0 < 203*ε.val*M).trans_le hx) hη (d := d) (e := e) (fun y hy => ?_) α hX l m hm
    obtain ⟨u,hyu⟩ := Set.mem_iUnion.mp (hFK' hy)
    have hrad := (hsig u).2 y hyu
    have h₀ : |y 0 - x 0| < x 0 := by
      have := (norm_le_pi_norm (y-x) 0).trans (Collision.norm_le_radius (y-x))
      rw [Pi.sub_apply,Real.norm_eq_abs] at this
      exact (this.trans_lt hrad).trans_le hx
    refine ⟨⟨by linarith only [(abs_lt.mp h₀).1],by linarith only [(abs_lt.mp h₀).2]⟩,fun z hz => hin z ?_⟩
    have h₁ := norm_sub_le_norm_sub_add_norm_sub z (spot y) (spot x)
    linarith only [h₁,hz,spot_le x y,hrad]
  have hprice := plan_price hval hreg (Grid.Net.law H).toMeasure (Sensor.intensity k ε) hR hm₀ htest
  change |L (complexify Q (entry Q W H k hk M ε x i j))| ≤ _
  refine hprice.trans ?_
  rw [abs_of_nonneg hint,show (180:ℝ)*2 = 360 by norm_num]
  have h₁ : ‖L‖ * (R⁻¹^6 * waste I (Signal.rate (cap W k)) (max 2 (cap W k))) ≤
      ‖l‖ * (R⁻¹^6 * waste I (Signal.rate (cap W k)) (max 2 (cap W k))) :=
    mul_le_mul_of_nonneg_right hL (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add_right h₁ _) htup.le) two_pos.le) _) hint).trans_eq ?_
  unfold Equator.Rigid.Special.Axis.Divergence.Field.weight Equator.Rigid.Special.Axis.Divergence.Field.excess
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Phase
end
