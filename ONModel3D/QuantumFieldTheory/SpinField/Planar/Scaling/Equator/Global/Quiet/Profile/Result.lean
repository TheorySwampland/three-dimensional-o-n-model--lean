module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Measurable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Part
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The curvature chart of a visit to a compact set of conformal
clusters. Its profile is the magnetic reading at the pole of the round
source on the actual lattice. The finite part of the limiting profile is
the spherical constant of the cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical Critical.Interaction NonGaussian MeasureTheory Filter Set Real
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Selection.Speed (spacing)
open Sphere
open Rigid.Special (primaryLaws)
open Peak.Curvature (Chart Controlled HasPart scale tendsto_scale)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {F : Set (FieldLaw 2)} {ξ s : ℝ}

/-- Outer cutoff of the source: chord squared at most exp (2 x) in units of the curvature radius. -/
def far (x s : ℝ) : ℝ := exp x * exp (-(log s/2))

theorem far_pos (x s : ℝ) : 0 < far x s := by unfold far; positivity

theorem far_measurable (x : ℝ) : Measurable (far x) := by unfold far; fun_prop

theorem far_ge {x s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) : exp x ≤ far x s :=
  le_mul_of_one_le_right (exp_pos x).le (one_le_exp (by linarith only [log_nonpos hs.1.le hs.2]))

/-- The magnetic profile of the visit from L to R at step j. -/
def visitProfile (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (β γ L R : ℝ) (j : ℕ) : ℝ → ℝ :=
  magnetic hν S j (far (γ*scale β L R j)) (far_pos _)

open Classical in
/-- The spherical curvature profile of a conformal cluster. -/
def limitProfile (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (P : FieldLaw 2) (s : ℝ) : ℝ :=
  if h : P ∈ primaryLaws ν S p then
    profile (freeEnergy hν hS hp h.1 h.2.choose_spec.1) (3-h.2.choose) s else 0

theorem law_width {n : ℕ} (hn : 0 < n) :
    law ν S (probeUnit ν S p) (mesh n) = (law ν S (probeUnit ν S p) ∘ spacing) (log n) := by
  refine congrArg _ (Subtype.ext ?_)
  rw [mesh_val hn]
  change _ = exp (-log n)
  rw [exp_neg,exp_log (Nat.cast_pos.mpr hn)]

theorem log_width (t : ℝ) (ht : 0 ≤ t) : log (width t) ∈ Icc t (t+1) := by
  have hw : (0:ℝ) < width t := Nat.cast_pos.mpr (width_pos t)
  refine ⟨(le_log_iff_exp_le hw).mpr (Nat.le_ceil _),(log_le_iff_le_exp hw).mpr ?_⟩
  have h₁ : (width t : ℝ) ≤ exp t+1 := (Nat.ceil_lt_add_one (exp_pos t).le).le
  have h₂ := one_le_exp ht
  have h₃ : 2 ≤ exp 1 := by have := add_one_le_exp (1:ℝ); linarith only [this]
  rw [exp_add]
  nlinarith only [h₁,h₂,h₃]

/-- The magnetic chart. All other charts of the exchange are corrections of this one. -/
theorem magnetic_chart (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hF : F ⊆ primaryLaws ν S p) (hc : IsCompact F) {β : ℝ} (hβ : 0 < β) :
    ∃ O : Set (FieldLaw 2), IsOpen O ∧ F ⊆ O ∧
      ∃ A : Chart (law ν S (probeUnit ν S p) ∘ spacing) F O (fun P => -Level.part hν hS hp P),
        A.β = β ∧ A.γ = 1/2 ∧ A.profile = visitProfile hν S β (1/2) := by
  obtain ⟨ε,hε,hcon⟩ := magnetic_controlled (S := S) hν hS
  obtain ⟨K,hK,O₁,ho₁,hF₁,M₁,h₁⟩ := pressure hν hS hp hF hc hε
  obtain ⟨O₂,ho₂,hF₂,M₂,h₂⟩ := steady hν hS hp hF hc
  obtain ⟨C,x₀,N₀,hC,hx₀,hctl⟩ := hcon hK
  let Y := law ν S (probeUnit ν S p) ∘ spacing
  have hlarge : ∀ᶠ T : ℝ in atTop, 0 ≤ T ∧ ((max N₀ (max M₁ M₂) : ℕ):ℝ) ≤ exp T ∧
      2*x₀ ≤ T^(β+β) := by
    filter_upwards [eventually_ge_atTop (0:ℝ),tendsto_exp_atTop.eventually_ge_atTop
      ((max N₀ (max M₁ M₂) : ℕ):ℝ),(tendsto_rpow_atTop (add_pos hβ hβ)).eventually_ge_atTop (2*x₀)]
      with T a b c using ⟨a,b,c⟩
  obtain ⟨T,hT₀,hT₁,hT₂⟩ := hlarge.exists
  let D := max 4 (2*x₀)
  have hready {L R : ℝ} (hL : T ≤ L) (hO : ∀ s ∈ Icc L R, Y s ∈ O₁ ∩ O₂) {j : ℕ}
      (hl : D ≤ (j:ℝ)-L) (hr : D ≤ R-j) :
      Controlled C (1/2*scale β L R j) (visitProfile hν S β (1/2) L R j) := by
    obtain ⟨hl₁,hl₂⟩ := max_le_iff.mp hl
    obtain ⟨hr₁,hr₂⟩ := max_le_iff.mp hr
    have hj : T ≤ j := by linarith only [hL,hl₁]
    have hj₀ : (0:ℝ) ≤ j := hT₀.trans hj
    let x := 1/2*scale β L R j
    have hx₁ : x ≤ 1/2*((j:ℝ)-L) := mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    have hx₂ : x ≤ 1/2*(R-j) := mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    have hx : x₀ ≤ x := by
      have : 2*x₀ ≤ scale β L R j := le_min (hT₂.trans (rpow_le_rpow hT₀ hj (by positivity)))
        (le_min hl₂ hr₂)
      dsimp only [x]
      linarith only [this]
    have hw : ((max N₀ (max M₁ M₂) : ℕ):ℝ) ≤ width j :=
      hT₁.trans ((exp_le_exp.mpr hj).trans (Nat.le_ceil _))
    have hw' : max N₀ (max M₁ M₂) ≤ width j := by exact_mod_cast hw
    obtain ⟨hN₀,hM⟩ := max_le_iff.mp hw'
    obtain ⟨hM₁,hM₂⟩ := max_le_iff.mp hM
    have hwl := log_width (j:ℝ) hj₀
    have hwp : (0:ℝ) < width j := Nat.cast_pos.mpr (width_pos _)
    refine hctl (far_pos _) hN₀ hx (hx₁.trans (by linarith only [hL,hT₀,hj₀])) ⟨fun r h h' => ?_,fun l hl => ?_⟩
      (fun s hs => far_ge hs) (magnetic_measurable hν hS j (far_pos _) (far_measurable _))
    · have hr₀ : 0 < r := (width_pos _).trans_le h
      refine h₁ r (hM₁.trans h) ?_
      rw [law_width hr₀]
      refine (hO _ ⟨?_,?_⟩).1
      · have := log_le_log hwp (Nat.cast_le.mpr h : (width j:ℝ) ≤ r)
        linarith only [this,hwl.1,hl₁]
      · have hle := log_le_log (Nat.cast_pos.mpr hr₀) h'
        rw [log_mul (exp_pos _).ne' hwp.ne',log_exp] at hle
        change log r ≤ x+log (width j) at hle
        linarith only [hle,hx₂,hwl.2,hr₁]
    · have hl2 : l ≤ 1 := hl.2.trans ((log_le_sub_one_of_pos two_pos).trans_eq (by norm_num))
      have hjl : 0 ≤ (j:ℝ)+l := add_nonneg hj₀ hl.1
      have hwm := log_width _ hjl
      refine h₂ _ (hM₂.trans (width_mono (le_add_of_nonneg_right hl.1))) ?_
      rw [law_width (width_pos _)]
      exact (hO _ ⟨by linarith only [hwm.1,hl.1,hl₁],by linarith only [hwm.2,hl2,hr₁]⟩).2
  refine ⟨O₁ ∩ O₂,ho₁.inter ho₂,subset_inter hF₁ hF₂,{
    β := β
    γ := 1/2
    T := T
    D := D
    C := C
    profile := visitProfile hν S β (1/2)
    sphere := limitProfile hν hS hp
    power := hβ
    rate := by norm_num
    estimate := fun L R hL hO j hl hr => hready hL hO hl hr
    pointwise := fun t L R P hP hL hO hl hr hY s hs => ?_
    finite := fun P hP => ?_ },rfl,rfl,rfl⟩
  · have hprim := hF hP
    obtain ⟨hsc,hconf⟩ := hprim.2.choose_spec
    have ht : Tendsto (fun i => (t i:ℝ)) atTop atTop :=
      tendsto_atTop_mono' atTop ((hl.eventually_ge_atTop 0).mono fun _ h => sub_nonneg.mp h) hL
    have hshift : Tendsto (fun i => log (width (t i:ℝ)) - t i) atTop (𝓝 0) := by
      have h := (width_exp.comp ht).log one_ne_zero
      rw [log_one] at h
      refine h.congr fun i => ?_
      simp only [Function.comp_apply]
      rw [log_div (Nat.cast_ne_zero.mpr (width_pos _).ne') (exp_pos _).ne',log_exp]
    have hlaw : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (width (t i:ℝ)))) atTop (𝓝 P) := by
      refine (Rigid.Special.primary_shift hν hS hp _ ht P hprim hY _ 0 hshift).congr fun i => ?_
      rw [law_width (width_pos _),add_sub_cancel]
    have hfar : Tendsto (fun i => far (1/2*scale β (L i) (R i) (t i)) s) atTop atTop := by
      unfold far
      exact (tendsto_exp_atTop.comp ((tendsto_scale hβ ht hl hr).const_mul_atTop
        (by norm_num))).atTop_mul_const (exp_pos _)
    have h := magnetic_limit hν hS hp hprim.1 hsc hconf ht hlaw hs
      (fun i => far_pos (1/2*scale β (L i) (R i) (t i))) hfar
    have he : limitProfile hν hS hp P s =
        profile (freeEnergy hν hS hp hprim.1 hsc) (3-hprim.2.choose) s := by
      unfold limitProfile
      rw [dite_eq_left hprim]
    rw [he]
    exact h
  · have hprim := hF hP
    obtain ⟨hsc,hconf⟩ := hprim.2.choose_spec
    obtain ⟨_,_,_,f,_,_,hf,_⟩ := Barrier.finite_part hν hS hp hprim.1 hsc hconf
    have hpart := Level.Part.eq hν hS hp ⟨hprim.1,_,hsc,hconf,hf⟩
    have he : limitProfile hν hS hp P = profile (freeEnergy hν hS hp hprim.1 hsc) (3-hprim.2.choose) := by
      funext s
      unfold limitProfile
      rw [dite_eq_left hprim]
    rw [he,neg_neg,hpart]
    exact hf

/-- Curvature profiles of visits to a compact set of conformal clusters. -/
theorem chart (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hF : F ⊆ primaryLaws ν S p) (hc : IsCompact F) (hξ : 0 < ξ) :
    ∃ O : Set (FieldLaw 2), (∀ P ∈ F, O ∈ 𝓝 P) ∧
      ∃ A : Chart (law ν S (probeUnit ν S p) ∘ spacing) F O (fun P => -Level.part hν hS hp P),
        A.β < ξ := by
  obtain ⟨O,ho,h,A,hβ,_⟩ := magnetic_chart hν hS hp hF hc (half_pos hξ)
  exact ⟨O,fun P hP => ho.mem_nhds (h hP),A,hβ.trans_lt (half_lt_self hξ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
end
