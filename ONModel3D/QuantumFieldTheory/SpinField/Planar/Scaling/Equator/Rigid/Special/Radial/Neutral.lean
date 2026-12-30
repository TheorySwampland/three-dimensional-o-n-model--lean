module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Sector
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! The current on the operators fixed by the symmetry group. The field with a
large cut-off annihilates the vacuum in the limit, by scaling. If it acts as
the energy on a total set of vectors, then it implements the time translation
on every smooth local operator whose vectors lie in the closed span of the set. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H} {A B : ℝ → VonNeumannAlgebra H} {Ω : H}
    {g : Germ R heat (Fin 3)} {hR : Shift R}
    {hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v)} {hc : Clock (time R) heat}

/-- The radius grows geometrically. -/
@[expose] def grow (r : ℝ) (hr : 0 < r) (n : ℕ) : {r : ℝ // 0 < r} := ⟨2^n * r,by positivity⟩

variable (hL : Localized Ω (g.heated hR hT) hc (fun i : {r : ℝ // 0 < r} => A i.val)
      (fun i => B i.val) (fun i => window i.val i.property))

/-- The cut-off field on the vacuum tends to zero at large radius. -/
theorem vacuum_limit {V : Motion H} (d : Dilation g A Ω V 2) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => hL.current.field (grow r hr n) hL.current.base) atTop (𝓝 0) := by
  let x (n : ℕ) := hL.current.field (grow r hr n) hL.current.base
  have hs (n : ℕ) : ‖x (n+1)‖ = 2⁻¹ * ‖x n‖ := by
    have h := d.field_scale hR hT hc (grow r hr n).property ⟨Ω,fixed_orbit hL.fixed⟩
    have h₁ : (⟨V Ω,d.orbit_mem (fixed_orbit hL.fixed)⟩ : orbit (time R)) =
        ⟨Ω,fixed_orbit hL.fixed⟩ := Subtype.ext d.vacuum
    rw [h₁] at h
    have h₂ : x (n+1) = (2:ℝ)⁻¹ • V (x n) := by
      have he : grow r hr (n+1) = ⟨2 * (grow r hr n).val,mul_pos two_pos (grow r hr n).property⟩ :=
        Subtype.ext (by change 2^(n+1) * r = 2 * (2^n * r); ring)
      change hL.current.field (grow r hr (n+1)) hL.current.base = _
      rw [he]
      exact h
    rw [h₂,norm_smul,V.norm_map]
    norm_num
  have hn (n : ℕ) : ‖x n‖ = (2⁻¹:ℝ)^n * ‖x 0‖ := by
    induction n with
    | zero => rw [pow_zero,one_mul]
    | succ n ih => rw [hs,ih,pow_succ]; ring
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹:ℝ)) (by norm_num) (by norm_num)).mul_const ‖x 0‖
  rw [zero_mul] at hl
  exact hl.congr fun n => (hn n).symm

/-- The energy on the smooth vectors is symmetric and gives the derivation on the vacuum. -/
theorem derive_vacuum {r : ℝ} {Z : H →L[ℂ] H} (hZ : Z ∈ smooth (time R) (A r))
    (hΩ : ∀ t, time R t Ω = Ω) : derive (time R) Z Ω = energy (time R) (Z Ω) := by
  have h : (fun t => time R t (Z Ω)) = fun t => moved (time R) Z t Ω := by
    funext t
    have h₁ := moved_apply (U := time R) (X := Z) t Ω
    rw [hΩ] at h₁
    exact h₁.symm
  have hd : HasDerivAt (fun t => moved (time R) Z t Ω) (deriv (moved (time R) Z) 0 Ω) 0 :=
    ((ContinuousLinearMap.apply ℂ H Ω).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hasDeriv hZ 0)
  rw [energy,h,hd.deriv]
  rfl

/-- It suffices to test the large windows on the one vector of the operator. -/
theorem neutral_at {V : Motion H} (d : Dilation g A Ω V 2)
    (hO : ∀ {r s}, 0 < r → r ≤ s → A r ≤ A s) {S : Set (orbit (time R))}
    {i : {r : ℝ // 0 < r}} {Z : H →L[ℂ] H} (hZ : Z ∈ hL.current.ops i)
    (hS : ∀ w ∈ S, Tendsto (fun n =>
      ⟪(hL.current.field (grow i.val i.property n) w : H),Z Ω⟫_ℂ) atTop (𝓝 ⟪energy (time R) w.val,Z Ω⟫_ℂ))
    (hsym : ∀ w ∈ S, ⟪w.val,energy (time R) (Z Ω)⟫_ℂ = ⟪energy (time R) w.val,Z Ω⟫_ℂ)
    (hspan : hL.current.defect hZ hL.current.base ∈
      (Submodule.span ℂ (Subtype.val '' S)).topologicalClosure) :
    hL.current.defect hZ hL.current.base = 0 := by
  let K := hL.current
  let x := K.defect hZ K.base
  have hw (w : orbit (time R)) (hw : w ∈ S) : ⟪w.val,x⟫_ℂ = 0 := by
    let k (n : ℕ) := grow i.val i.property n
    have hk (n : ℕ) : Z ∈ K.ops (k n) := smooth_mono (hO i.property (by
      change i.val ≤ 2^n * i.val
      exact le_mul_of_one_le_left i.property.le (one_le_pow₀ (by norm_num)))) hZ
    have hform (n : ℕ) : ⟪w.val,x⟫_ℂ = ⟪energy (time R) w.val,Z Ω⟫_ℂ - ⟪K.field (k n) w,Z Ω⟫_ℂ +
        ⟪w.val,Z (K.field (k n) K.base)⟫_ℂ := by
      have h₁ : x = K.defect (hk n) K.base := K.defect_same hZ (hk n)
      have h₂ := K.symmetric (k n) w ⟨Z Ω,K.stable (hk n) _ K.vacuum⟩
      rw [h₁]
      change ⟪w.val,derive (time R) Z Ω - (K.field (k n) ⟨Z Ω,_⟩ - Z (K.field (k n) K.base))⟫_ℂ = _
      rw [inner_sub_right,inner_sub_right,derive_vacuum hZ hL.fixed,
        hsym w hw,h₂]
      ring
    have hl₁ : Tendsto (fun n => ⟪K.field (k n) w,Z Ω⟫_ℂ) atTop (𝓝 ⟪energy (time R) w.val,Z Ω⟫_ℂ) :=
      hS w hw
    have hl₂ : Tendsto (fun n => ⟪w.val,Z (K.field (k n) K.base)⟫_ℂ) atTop (𝓝 0) := by
      have h := (Z.continuous.tendsto _).comp (vacuum_limit hL d i.property)
      rw [map_zero] at h
      have h₂ := (tendsto_const_nhds (x := w.val)).inner (𝕜 := ℂ) h
      rw [inner_zero_right] at h₂
      exact h₂
    have hl := ((tendsto_const_nhds (x := ⟪energy (time R) w.val,Z Ω⟫_ℂ)).sub hl₁).add hl₂
    rw [sub_self,add_zero] at hl
    exact tendsto_nhds_unique (tendsto_const_nhds.congr hform) hl
  have hx (y : H) (hy : y ∈ (Submodule.span ℂ (Subtype.val '' S)).topologicalClosure) : ⟪y,x⟫_ℂ = 0 := by
    refine closure_minimal (s := (Submodule.span ℂ (Subtype.val '' S) : Set H)) (t := {y | ⟪y,x⟫_ℂ = 0})
      (fun y hy => ?_) (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w,h,rfl⟩ := hy
      exact hw w h
    | zero => exact inner_zero_left _
    | add y z _ _ hy hz =>
      change ⟪y + z,x⟫_ℂ = 0
      rw [inner_add_left,show ⟪y,x⟫_ℂ = 0 from hy,show ⟪z,x⟫_ℂ = 0 from hz,add_zero]
    | smul c y _ hy =>
      change ⟪c • y,x⟫_ℂ = 0
      rw [inner_smul_left,show ⟪y,x⟫_ℂ = 0 from hy,mul_zero]
  exact inner_self_eq_zero.mp (hx x hspan)

/-- A total set on which large cut-off fields act as the energy determines the
defect on all operators whose defect lies in its closed span. -/
theorem neutral_zero {V : Motion H} (d : Dilation g A Ω V 2)
    (hO : ∀ {r s}, 0 < r → r ≤ s → A r ≤ A s) {S : Set (orbit (time R))}
    (hS : ∀ w ∈ S, ∀ r (hr : 0 < r), ∀ v ∈ orbit (time R),
      Tendsto (fun n => ⟪(hL.current.field (grow r hr n) w : H),v⟫_ℂ) atTop (𝓝 ⟪energy (time R) w.val,v⟫_ℂ))
    (hsym : ∀ w ∈ S, ∀ v ∈ orbit (time R),
      ⟪w.val,energy (time R) v⟫_ℂ = ⟪energy (time R) w.val,v⟫_ℂ)
    {i : {r : ℝ // 0 < r}} {Z : H →L[ℂ] H} (hZ : Z ∈ hL.current.ops i)
    (hspan : hL.current.defect hZ hL.current.base ∈
      (Submodule.span ℂ (Subtype.val '' S)).topologicalClosure) :
    hL.current.defect hZ hL.current.base = 0 :=
  neutral_at hL d hO hZ
    (fun w hw => hS w hw i.val i.property (Z Ω) (smooth_orbit hZ (fixed_orbit hL.fixed)))
    (fun w hw => hsym w hw (Z Ω) (smooth_orbit hZ (fixed_orbit hL.fixed))) hspan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
