module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One elimination step for magnetic tables. All conformal images of the
remainder have a price which is smaller by a fixed high power of the
scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius flow)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Eliminate (Label pointVector realize low step)
open scoped Ring InnerProductSpace Topology

namespace Table

/-- The unit of length. All inner tables live in this small ball. -/
def unit : ℝ := 1/1024

theorem unit_pos : 0 < unit := by unfold unit; norm_num

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- A table keeps its price at a larger wall. -/
theorem widen (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}, Q ∈ clusterLaws ν F p →
      ∀ {T : Table} {ρ R M : ℝ}, 0 < ρ → 4*ρ < R → T ∈ Clean (ball 0 ρ) →
        Priced hν F p Q T ρ M → Priced hν F p Q T R (C*M) := by
  obtain ⟨C,hC,hc⟩ := product hν
  refine ⟨C,hC,fun {F p Q} hQ {T ρ R M} hρ hR hT h => ?_⟩
  have hp := hc hQ (R := R) (fun _ : Fin 1 => (0 : Point 2)) (fun _ => ρ) (fun _ => M) (fun _ => T)
    (by linarith only [hρ,hR]) (fun _ => hρ) (fun _ => hT)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun _ => by rw [norm_zero,zero_add]; exact hR) (fun _ => h)
  have he : place (0 : Point 2) T = T := push_id hT (fun x _ => add_zero x) fun _ _ => rfl
  simpa only [Finset.univ_unique,Finset.prod_singleton,pow_one,he] using hp

/-- The norm of a table with small low part decays on all larger spheres,
and so do all reflected images. The constants do not depend on the scale. -/
theorem reflected_decay (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}, IsRawField F → p ≠ 0 →
      Q ∈ clusterLaws ν F p → Letter.Packet.Field.Radial.System Q Δ →
      ∀ {Z : Table} {h : Motion} {S M N δ : ℝ}, Crossing h 0 unit S → 0 ≤ M → 0 ≤ N → 0 ≤ δ →
        Z ∈ Clean (Inner 0 unit) → Moved hν F p Q Δ Z 0 unit M →
        (∀ t, UnitRadius t → ‖step Q Δ t (state (normalizedKernel Q) Δ Z)‖ ≤ (δ + t^44) * N) →
        value (normalizedKernel Q) (act Δ h Z * reflect (h.weight 0 * S) (act Δ h Z)) ≤
          (δ + (2/S)^44) * (N * (C*M)) := by
  obtain ⟨C,hC,hc⟩ := crossing_bound hν
  refine ⟨C,hC,?_⟩
  intro F p Q Δ hS hp hQ s Z h S M N δ d hM hN hδ hZ hmov hdec
  have hS' := d.positive
  have hlow : 4 ≤ S := by
    have := d.low
    unfold unit at this
    linarith only [this]
  have hZ' : Z ∈ Clean (Inner 0 1) := clean_mono (inner_mono (by unfold unit; norm_num)) hZ
  have h₁ := hc hS hp hQ s.geometry.conformal d hZ hmov
  rw [sphere_state s.geometry.conformal s.geometry.bounded (half_pos hS')
    (by linarith only [hlow]) hZ',inv_div] at h₁
  have ht : UnitRadius (2/S) := ⟨by positivity,(div_le_one hS').mpr (by linarith only [hlow])⟩
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (hdec _ ht) 2
  have h₃ : 0 ≤ (δ + (2/S)^44) * (N * (C*M)) := by positivity
  refine le_of_sq_le_sq (h₁.trans ?_) h₃
  calc
    _ ≤ ((δ + (2/S)^44) * N)^2 * (C*M)^2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
    _ = _ := by ring

/-- One step in the unit frame. The inner tables are fixed first, then
the scale, then the outer rows. -/
theorem contraction (hν : IsFreeBoundaryState betaChi ν) {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} (hS : IsRawField F) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν F p) (s₀ : Letter.Packet.Field.Radial.System Q Δ)
    {A₀ : ℝ} (hA₀ : 0 ≤ A₀) :
    ∀ᶠ B : ℕ in atTop, ∀ {Z : Table} {M δ : ℝ}, 0 ≤ M → 0 ≤ δ → (B:ℝ)^44 * δ ≤ 1 →
      Z ∈ Clean (Inner 0 unit) → Moved hν F p Q Δ Z 0 unit (A₀*M) →
      (∀ t, UnitRadius t → ‖step Q Δ t (state (normalizedKernel Q) Δ Z)‖ ≤
        (δ + t^44) * (A₀*M)) →
      Moved hν F p Q Δ Z 0 (B*unit) (((B:ℝ)⁻¹)^20 * M) := by
  obtain ⟨C₂,hC₂,h₂⟩ := reflected_decay hν
  obtain ⟨C₃,hC₃,h₃⟩ := transfer hν (b := 22) (by norm_num)
  obtain ⟨C₄,hC₄,h₄⟩ := widen hν
  let K₁ := A₀*(C₂*A₀)
  let K₂ := (1 + 2^22) * Real.sqrt K₁
  let K₃ := C₃ * 512^22 * (2^22 * (C₄ * A₀) + K₂)
  have hK₁ : 0 ≤ K₁ := by unfold K₁; positivity
  have hK₂ : 0 ≤ K₂ := by unfold K₂; positivity
  have hsq : Tendsto (fun B : ℕ => (B:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4096,hsq.eventually_ge_atTop K₃] with B hB hBK
  intro Z M δ hM hδ hδB hZ hmov hdec h h₀ hf
  have hB' : (4096:ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : (0:ℝ) < B := by linarith only [hB']
  let w := h.weight 0
  have hw : 0 < w := Motion.weight_pos hf.center
  have hf₁ : Far h 0 unit 1024 := hf.relax unit_pos (by norm_num) (by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact le_mul_of_one_le_left unit_pos.le (by linarith only [hB']))
  have hf₂ : Far h 0 unit 64 := hf₁.relax unit_pos le_rfl (by
    linarith only [unit_pos])
  let Y := act Δ h Z
  have hin₀ : Y ∈ Clean (ball 0 (2*(w*unit))) :=
    act_inside h (clean_mono (inner_ball 0 unit) hZ) hf₂ h₀
  have hsmall : 2*(w*unit) ≤ 2*w := by
    unfold unit
    linarith only [hw]
  have hin : Y ∈ Clean (ball 0 (2*w)) := clean_mono (ball_subset_ball hsmall) hin₀
  have hP : Priced hν F p Q Y (2*w) (C₄*(A₀*M)) := by
    refine h₄ hQ (mul_pos two_pos (mul_pos hw unit_pos)) ?_ hin₀ (hmov h h₀ hf₁)
    unfold unit
    linarith only [hw]
  have hR : 2*(2*w) < 2*(w*(B*unit)) := by
    unfold unit
    nlinarith only [mul_le_mul_of_nonneg_left hB' hw.le,hw]
  have hres := h₃ hS hp hQ (T := Y) (A := w^22 * K₂ * M) (mul_pos two_pos hw) hR (by positivity)
    hin hP fun s hs => ?_
  · refine hres.mono ?_
    simp only [Real.rpow_ofNat]
    have hden : 0 < (2*(w*(B*unit)))^22 := by have := unit_pos; positivity
    rw [div_le_iff₀ hden]
    have he₁ : C₃ * ((2*w)^22 * (C₄*(A₀*M)) + w^22 * K₂ * M) =
        C₃ * (2^22*(C₄*A₀) + K₂) * (w^22 * M) := by ring
    have he₂ : ((B:ℝ)⁻¹)^20 * M * (2*(w*(B*unit)))^22 = (B:ℝ)^2 * (1/512)^22 * (w^22*M) := by
      unfold unit
      field_simp
      norm_num
      ring
    rw [he₁,he₂]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have he₃ : C₃ * (2^22*(C₄*A₀) + K₂) = K₃ * (1/512)^22 := by
      unfold K₃
      ring
    rw [he₃]
    exact mul_le_mul_of_nonneg_right hBK (by positivity)
  · simp only [Real.rpow_ofNat]
    let S := s/w
    have hsS : w*S = s := mul_div_cancel₀ s hw.ne'
    have hSlow : 4 ≤ S := by
      refine (le_div_iff₀ hw).mpr ?_
      linarith only [hs.1]
    have hShigh : S ≤ 2*(B*unit) := by
      refine (div_le_iff₀ hw).mpr ?_
      linarith only [hs.2]
    have hSpos : 0 < S := by linarith only [hSlow]
    have hSB : S ≤ B := by
      unfold unit at hShigh
      linarith only [hShigh,hBpos]
    have d : Crossing h 0 unit S := by
      refine ⟨h₀,unit_pos,?_,?_⟩
      · unfold unit
        linarith only [hSlow]
      · have hfar := hf.far
        linarith only [hfar,hShigh,mul_pos hBpos unit_pos]
    have hval := h₂ hS hp hQ s₀ d (mul_nonneg hA₀ hM) (mul_nonneg hA₀ hM) hδ hZ hmov hdec
    change value (normalizedKernel Q) (Y * reflect (w*S) Y) ≤ _ at hval
    rw [hsS] at hval
    have ht : 0 ≤ 2/S := by positivity
    have hbound : Real.sqrt (value (normalizedKernel Q) (Y * reflect s Y)) ≤
        (Real.sqrt δ + (2/S)^22) * (Real.sqrt K₁ * M) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,hval.trans ?_⟩
      have hs₁ := Real.sq_sqrt hδ
      have hs₂ := Real.sq_sqrt hK₁
      have h₅ : δ + (2/S)^44 ≤ (Real.sqrt δ + (2/S)^22)^2 := by
        have h₆ : 0 ≤ Real.sqrt δ * (2/S)^22 := by positivity
        calc
          _ = Real.sqrt δ^2 + ((2/S)^22)^2 := by rw [hs₁,← pow_mul]
          _ ≤ _ := by linarith only [h₆,add_sq (Real.sqrt δ) ((2/S)^22)]
      calc
        _ = (δ + (2/S)^44) * (K₁*M^2) := by unfold K₁; ring
        _ ≤ (Real.sqrt δ + (2/S)^22)^2 * (K₁*M^2) :=
          mul_le_mul_of_nonneg_right h₅ (by positivity)
        _ = _ := by rw [mul_pow,mul_pow,hs₂]
    have h₆ : S^22 * Real.sqrt δ ≤ 1 := by
      refine le_of_sq_le_sq ?_ zero_le_one
      rw [mul_pow,Real.sq_sqrt hδ,← pow_mul,one_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hSpos.le hSB 44) hδ).trans hδB
    have h₇ : S^22 * (2/S)^22 = 2^22 := by
      rw [← mul_pow,mul_div_cancel₀ _ hSpos.ne']
    calc
      _ ≤ s^22 * ((Real.sqrt δ + (2/S)^22) * (Real.sqrt K₁ * M)) :=
        mul_le_mul_of_nonneg_left hbound (by rw [← hsS]; positivity)
      _ = w^22 * ((S^22 * Real.sqrt δ + S^22 * (2/S)^22) * (Real.sqrt K₁ * M)) := by
        rw [← hsS]
        ring
      _ ≤ w^22 * ((1 + 2^22) * (Real.sqrt K₁ * M)) := by
        rw [h₇]
        gcongr
      _ = _ := by unfold K₂; ring

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
