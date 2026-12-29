module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Word.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Physical

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Word

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (Whole step step_norm step_vacuum step_positive)
open Time (TestedSpan)
open scoped ComplexInnerProductSpace Real
local notation "Config" => SpinConfiguration 2
local notation "Ω(" v ")" => UniqueCFT.Entropy.Planar.vacuum face (ProbabilityMeasure.toMeasure v)

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {j : Fin 3} {b : Bool} {m : ℤ} {v : Whole ν} {T : Whole ν →L[ℂ] Whole ν}

open Cone.Position (transport offset2 transport_step transport_neg transport_vacuum)
open UniqueCFT.Entropy
open Light.Plane (family count InBox Discrete FiniteReading)
open Light.Ultra (operators sections)
open Assembly (tested_one tested_fixed tested_fixed_star)

variable {i : Fin 2} {K C : ℝ} {k : ℕ} {d : Sweep.Site}

open Cone.Position (travel travel_apply fixed_transport)
open Cone.Ray (Beyond count_limit)
open Light.Plane (vacuum wholePower)
open Light.Ultra (act act_apply)

variable {t : ℕ → ℝ} {U : Ultrafilter ℕ}

theorem nearer {R S : ℝ} {p : ℕ → ℕ} (h : R ≤ S) (hp : Beyond U t S p) :
    Beyond U t R p :=
  hp.mono fun n hn => (mul_le_mul_of_nonneg_right h (Real.exp_pos (t n)).le).trans hn

/-- A single normalization and a single distance suffice for all
translations of a given word out along the selected ray. -/
theorem distant (ht : Tendsto t U atTop) (i : Fin 2) (b : Bool)
    {m : ℕ → ℤ} {D : ℝ} (hm : ∀ᶠ n in U, |(m n:ℝ)| ≤ D*Real.exp (t n))
    {ξ : sections (family ν)} (hξ : Discrete hν t ξ) :
    ∃ C R : ℝ, 0 < C ∧ ∀ p, Beyond U t R p → ∀ᶠ n in U,
      Damped hν b i.succ (m n) ((C:ℂ)⁻¹ • (travel hν i b p ξ).val n) := by
  induction hξ with
  | vacuum =>
    refine ⟨1,0,zero_lt_one,fun p _ => .of_forall fun n => ?_⟩
    change Damped hν b i.succ (m n) (((1:ℝ):ℂ)⁻¹ • transport hν (offset2 i b (p n)) (Ω(ν)))
    rw [transport_vacuum,Complex.ofReal_one,inv_one,one_smul]
    exact damped_vacuum (tested_one hν b i.succ_ne_zero (m n))
  | @delay ξ hx s hs ih =>
    obtain ⟨C,R,hC,h⟩ := ih
    refine ⟨C,R,hC,fun p hp => ?_⟩
    filter_upwards [h p hp,(count_limit ht hs).eventually_gt_atTop 0] with n hn hk
    exact moved_delay hn hk
  | @insert ξ hx s hs T hT ih =>
    obtain ⟨C,R,hC,h⟩ := ih
    obtain ⟨S,K,_,hK,hread⟩ := hT
    refine ⟨C*K,max R (S+D+1),mul_pos hC hK,fun p hp => ?_⟩
    filter_upwards [h p (nearer (le_max_left _ _) hp),nearer (le_max_right _ _) hp,hm,
      ht.eventually_ge_atTop 0,(count_limit ht hs).eventually_gt_atTop 0] with n hn hp' hm' ht' hk
    obtain ⟨B,hB,hT⟩ := hread n
    have hside := onSide_offset hB i b (m n) (p n) hm' hp' ht'
    exact moved_insert hn (fixed_transport hν (offset2 i b (p n)) hT) hside hK hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Word
end
