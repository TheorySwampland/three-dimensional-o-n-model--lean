module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Lifted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Vanish
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Twin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Vanish
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Decay
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Member
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Net
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The lifted components of the limit stress become local as the radius
vanishes. The width of the approximant is a fixed high power of the radius,
so the distance from the approximant vanishes together with it. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter Set QFTInfra.Foundation
open Critical.Rotation (Plane)
open Recovery.Plane (Realization)
open Equator.Loop.Time
open Light.Plane (rectangle localNet nested_le)
open Local (products Dominated spread times Gevrey order placed lifted_vanish)
open Radial (translate raised translate_moves)
open Slice
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response (mesh)
open Turn (Event)
open scoped Topology ComplexConjugate ContDiff

theorem spot_axis (b : ℝ) : spot (Pi.single 0 b) = 0 := by
  ext i
  fin_cases i <;> simp [spot,Reading.event_apply,Boundary.tail]

private theorem radius_small {A κ δ : ℝ} (hA : 0 ≤ A) (hκ : κ ≤ 1/2) (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 203*ε*depth A ε ≤ ε^κ ∧ 203*ε*depth A ε ≤ δ := by
  have h₀ : Tendsto (fun ε : ℝ => 203 * (ε^(1/4:ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const (0:ℝ) (1/4:ℝ) (Or.inr (by norm_num))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).const_mul 203
    rwa [Real.zero_rpow (by norm_num),mul_zero] at h
  filter_upwards [Stress.Fixed.Construction.Response.Coarse.absorb (by norm_num : (0:ℝ) < 1/4) A 1,
    Stress.Fixed.Construction.Response.Coarse.depth_large hA,
    h₀.eventually_le_const (lt_min one_pos hδ),self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
    with ε h₁ h₂ h₃ h₄ h₅
  have hp : 0 < ε := h₄
  rw [Real.rpow_one] at h₁
  replace h₁ := h₁.trans (Real.rpow_le_one hp.le (le_of_lt h₅) (by norm_num))
  have h₆ : 203*ε*depth A ε ≤ (203*ε^(1/4:ℝ)) * ε^(1/2:ℝ) := by
    have h₇ : ε = ε^(1/4:ℝ) * ε^(1/4:ℝ) * ε^(1/2:ℝ) := by
      rw [← Real.rpow_add hp,← Real.rpow_add hp]
      norm_num
    generalize depth A ε = D at h₁ h₂ ⊢
    calc
      _ = 203*(ε^(1/4:ℝ) * ε^(1/2:ℝ)) * (ε^(1/4:ℝ) * D) := by linear_combination 203*D*h₇
      _ ≤ 203*(ε^(1/4:ℝ) * ε^(1/2:ℝ)) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact h₁
      _ = _ := by ring
  have h₈ : ε^(1/2:ℝ) ≤ ε^κ := Real.rpow_le_rpow_of_exponent_ge hp (le_of_lt h₅) hκ
  have h₉ : ε^(1/2:ℝ) ≤ 1 := Real.rpow_le_one hp.le (le_of_lt h₅) (by norm_num)
  have h₁₀ := Real.rpow_nonneg hp.le (1/2:ℝ)
  constructor
  · exact h₆.trans (((mul_le_mul_of_nonneg_right (h₃.trans (min_le_left _ _)) h₁₀).trans_eq (one_mul _)).trans h₈)
  · exact h₆.trans ((mul_le_mul (h₃.trans (min_le_right _ _)) h₉ h₁₀ hδ.le).trans_eq (mul_one _))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hV : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "E" => Light.Plane.Hilbert hν (nested_le U hV) (ht.mono_left hu)
local notation "τ" => Light.Plane.time hν (nested_le U hV) (ht.mono_left hu)
local notation "Ω" => Light.Plane.origin hν (nested_le U hV) (ht.mono_left hu)
local notation "R" => plane hν hV (ht.mono_left hu)

variable {n : ℕ → ℕ} {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)} {A η d B : ℝ}

/-- The limit stress in the coordinates of events. -/
@[expose] def sheet (W : Grid.Window) (Y : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ)) (A : ℝ) (i j : Fin 3)
    (q : ℝ × Plane) : E :=
  stress r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A (point q) (Equiv.swap 1 2 i) (Equiv.swap 1 2 j)

private theorem parity (i j : Fin 3) : ((timeSign (Equiv.swap 1 2 i) * timeSign (Equiv.swap 1 2 j) : ℝ) : ℂ) =
    if (i = 0 ↔ j = 0) then 1 else -1 := by
  have h (i : Fin 3) : timeSign (Equiv.swap 1 2 i) = if i = 0 then -1 else 1 := by
    have : Equiv.swap (1 : Fin 3) 2 i = 0 ↔ i = 0 := by revert i; decide
    simp only [timeSign,this]
  rw [h,h]
  by_cases h₁ : i = 0 <;> by_cases h₂ : j = 0 <;> simp [h₁,h₂]

theorem component_vanish (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) (hA : 0 ≤ A) {e f : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hin : ∀ y : Plane, ‖y‖ < δ → Slice.chart y ∈ rectangle e f)
    {ψ : Event → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hg : Gevrey (fun j => ∫ q, |times ψ j q|) A₀) {h₀ : ℝ} (hτ : 0 < h₀) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (Φ : E →L[ℝ] F) (hΦ : ∀ x, ‖Φ x‖ ≤ ‖x‖)
    (hz : ∀ (m : ℕ) (B : Fin m → E →L[ℂ] E) (u : Fin m → ℝ) (c : ℂ),
      (∀ i, B i ∈ localNet hν (nested_le U hV) (ht.mono_left hu) (rectangle e f)) → (∀ i, |u i| ≤ h₀) →
      Φ (spread (translate τ R) ψ ((c • placed τ B u) Ω + star (c • placed τ B u) Ω)) = 0)
    {κ : ℝ} (hκ : 0 < κ) (hκ₁ : 60*κ ≤ η) (i j : Fin 3) :
    Tendsto (fun ε : Spacing => Φ (raised τ R ψ order (ε.val^κ)
      (Radial.real (sheet r hν hS ha hl hn hu hV ht he W Y k hk A) i j (ε.val^κ,0)))) widths (𝓝 0) := by
  have hC := time_clock hν hV (ht.mono_left hu)
  have hR := shifts hν hV (ht.mono_left hu)
  let N := localNet hν (nested_le U hV) (ht.mono_left hu) (rectangle e f)
  let i' := Equiv.swap 1 2 i
  let j' := Equiv.swap 1 2 j
  let c : ℂ := if (i = 0 ↔ j = 0) then 1 else -Complex.I
  let s : ℂ := ((timeSign i' * timeSign j' : ℝ) : ℂ)
  have hcs : conj c * s = c := by
    simp only [s,i',j',parity,c]
    split_ifs <;> simp
  have hc₁ : ‖c‖ = 1 := by
    simp only [c]
    split_ifs <;> simp
  have hc₂ : ‖conj c‖ = 1 := by rw [RCLike.norm_conj,hc₁]
  let X (ε : Spacing) := complexify Q (entry Q W Y k hk (depth A ε.val) ε (Pi.single 0 (ε.val^κ)) i' j')
  let P (ε : Spacing) := pair r hν hS ha hl hn hu (nested_le U hV) ht he (ε.val^κ) (X ε)
  let v (ε : Spacing) := wave r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A ε (Pi.single 0 (ε.val^κ)) i' j'
  let w (ε : Spacing) := stress r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A (Pi.single 0 (ε.val^κ)) i' j'
  have hreal (ε : Spacing) : Radial.real (sheet r hν hS ha hl hn hu hV ht he W Y k hk A) i j (ε.val^κ,0) = c • w ε := by
    simp only [Radial.real,sheet,point_axis,c,w,i',j']
    split_ifs
    · rw [one_smul]
    · rfl
  simp only [hreal]
  have hval : Tendsto (fun ε : Spacing => ε.val) widths (𝓝[>] 0) := tendsto_comap
  have hpos (ε : Spacing) : 0 < ε.val^κ := Real.rpow_pos_of_pos ε.property κ
  have hb : Tendsto (fun ε : Spacing => ε.val^κ) widths (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨widths_rate hκ,.of_forall hpos⟩
  have hη := K.rate
  have hη₁ := K.rate_le
  have hone : ∀ᶠ ε : Spacing in widths, ε.val ≤ 1 :=
    hval.eventually (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos))
  have hlarge : ∀ᶠ ε : Spacing in widths, 1 ≤ depth A ε.val :=
    hval.eventually (Stress.Fixed.Construction.Response.Coarse.depth_large hA)
  refine lifted_vanish (l := widths) (S := fun j => spread (translate τ R) (times ψ j))
    (K := fun ε => weight W k (depth A ε.val) ε.val⁻¹ ε)
    (r := fun ε => excess W k (depth A ε.val) ε.val⁻¹ ε + ε.val)
    (x := fun ε => (c • (P ε).1,conj c • (P ε).2)) (T := {B | B ∈ N}) (q := fun ε => B * ε.val^(η/2))
    ((translate_moves hC hR).smear hψ hc) hC hA₀ hg hτ hb Φ hΦ hz ?_ ?_ (weight_power hk hA hκ hval) ?_ ?_ ?_
  · filter_upwards [hval.eventually (radius_small hA (by linarith only [hκ₁,hη₁] : κ ≤ 1/2) (half_pos hδ)),hlarge,hone]
      with ε h₁ h₂ h₃
    have hx₀ : (Pi.single 0 (ε.val^κ) : Point 2) 0 = ε.val^κ := Pi.single_eq_same _ _
    obtain ⟨y,hy,hd⟩ := near_hull r hν hS ha hl hn hu (nested_le U hV) ht he hp hQ hn' hl' W Y k hk h₂ ε
      (Pi.single 0 (ε.val^κ)) i' j' (h₁.1.trans_eq hx₀.symm) (half_pos hδ) (d := e) (e := f) (fun y hy => by
        rw [spot_axis,sub_zero] at hy
        exact hin y (by linarith only [hy,h₁.2])) ((one_le_inv₀ ε.property).mpr h₃) ε.property
    rw [hx₀] at hy hd
    refine ⟨(c • y.1,conj c • y.2),?_,?_⟩
    · exact hy.turn fun v hv => Local.products_turn hC N.one_mem (fun c B hB => N.smul_mem hB c) (hpos ε) hc₁.le hv
    · refine le_trans (max_le ?_ ?_) hd
      · change ‖c • (P ε).1 - c • y.1‖ ≤ _
        rw [← smul_sub,norm_smul,hc₁,one_mul]
        exact norm_fst_le (P ε - y)
      · change ‖conj c • (P ε).2 - conj c • y.2‖ ≤ _
        rw [← smul_sub,norm_smul,hc₂,one_mul]
        exact norm_snd_le (P ε - y)
  · filter_upwards [hlarge,hone] with ε h₁ h₂
    exact weight_nonneg h₁ ((one_le_inv₀ ε.property).mpr h₂) ε
  · simpa using (excess_vanish hk hA hval).add (hval.mono_right nhdsWithin_le_nhds)
  · simpa using (widths_rate (half_pos hη)).const_mul B
  · filter_upwards [widths_small (by linarith only [hκ₁,hη] : 0 < η-κ) K.room,hone,hlarge] with ε h₁ h₂ h₃
    have hb₁ : ε.val^κ ≤ 1 := Real.rpow_le_one ε.property.le h₂ hκ.le
    have hsmall : ε.val^η ≤ d * ε.val^κ := by
      have h₄ : ε.val^η = ε.val^(η-κ) * ε.val^κ := by
        rw [← Real.rpow_add ε.property]
        congr 1
        ring
      rw [h₄]
      exact mul_le_mul_of_nonneg_right h₁ (hpos ε).le
    have h₅ : ‖v ε - w ε‖ ≤ B * ε.val^(η/2) := by
      refine (stress_error r hν hS ha hl hn hu (nested_le U hV) ht he K hp hn' hl' hQ (hpos ε) hb₁
        (Pi.single_eq_same (M := fun _ : Fin 3 => ℝ) 0 (ε.val^κ)).ge hsmall i' j').trans ?_
      have h₆ : (ε.val^κ)⁻¹^30 * ε.val^η = ε.val^(η-30*κ) := by
        rw [← Real.rpow_neg ε.property.le,← Real.rpow_natCast,← Real.rpow_mul ε.property.le,
          ← Real.rpow_add ε.property]
        congr 1
        push_cast
        ring
      rw [mul_assoc,h₆]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ε.property h₂ (by linarith only [hκ₁])) K.size.le
    have hP₁ : (P ε).1 = v ε := rfl
    have hP₂ : (P ε).2 = s • v ε := by
      have hcov := entry_covariant hν hS hp hn' hl' hQ W Y k hk h₃ ε
      have h₆ := flip_covariant hν hS ha hl hcov (Pi.single 0 (ε.val^κ)) (by rw [Pi.single_eq_same]) i' j'
      rw [Pi.single_eq_same] at h₆
      change state r hν hS ha hl hn hu (nested_le U hV) ht he (flip hν hS ha hl (ε.val^κ) (X ε)) = _
      rw [h₆]
      simp only [state,map_smul]
      rfl
    rw [hP₁,hP₂,smul_smul,hcs,← smul_sub,norm_smul,hc₁,one_mul]
    exact ⟨h₅,h₅⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
