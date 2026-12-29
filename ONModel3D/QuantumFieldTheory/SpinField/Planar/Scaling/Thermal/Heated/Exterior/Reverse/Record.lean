module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Outward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Cost.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Normalize at the final scale before invoking the finite prediction
record. This keeps the initial sup norm bounded even though the
unscaled bond divided by its thermal unit grows with the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Reverse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Displacement.Posterior
open Displacement.Report (wall)
open scoped Topology

open StatisticalMechanics.PhaseDiagram (bondValue_apply)
open Bond.Single.History.Moment (heat_local)

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest} {k : ℕ} {C : ℝ}

def normalized (ν : Bond.State) (n : ℕ) : Observable :=
  (-(Unit.p ν n)⁻¹) • (⇑(Unit.U ν 0) : Observable)

private theorem scalar (ν : Bond.State) : IsScalarProbe (Unit.U ν 0) := by
  have h := heat_local ν
  refine ⟨h.bounded,⟨1,h.depends⟩,fun O σ τ he => ?_⟩
  simp only [Unit.U,ContinuousMap.sub_apply,ContinuousMap.const_apply,bondValue_apply,he,
    O.inner_map_map]

private theorem rescale {ρ c : ℝ} {r s n : ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hc : 0 < c)
    (hr : 0 < r) (hs : r ≤ s) (hn : s ≤ n)
    (h : c * ((s:ℝ)/n)^ρ * Unit.p ν s ≤ Unit.p ν n) :
    ((r:ℝ)/n)^ρ * (Unit.p ν n)⁻¹ * Unit.p ν s ≤ c⁻¹ * ((r:ℝ)/s)^ρ := by
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hs' : (0:ℝ) < s := hr'.trans_le (Nat.cast_le.mpr hs)
  have hn' : (0:ℝ) < n := hs'.trans_le (Nat.cast_le.mpr hn)
  have hp := Unit.p_pos hν n
  rw [← div_mul_div_cancel₀ hs'.ne',Real.mul_rpow (by positivity)
    (by positivity),le_inv_mul_iff₀ hc]
  calc
    _ = ((r:ℝ)/s)^ρ * ((c * ((s:ℝ)/n)^ρ * Unit.p ν s) * (Unit.p ν n)⁻¹) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (by rw [← div_eq_mul_inv,div_le_one hp]; exact h)

theorem record (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (hc : 0 < C) (hf : Dose.Transport.Flow ν k C) :
    ∃ (r : ℕ) (A B K ρ : ℝ), Costs r A B ∧ 0 < K ∧ 0 < ρ ∧ ρ < 3 ∧
      ∀ n : ℕ, r ≤ n →
        let X := (((r:ℝ)/n)^ρ) • normalized ν n
        Local r X ∧ (∀ σ, |X σ| ≤ K) ∧
        ∀ s : ℕ, r ≤ s → s ≤ n → prediction X s ≤ K * ((r:ℝ)/s)^ρ := by
  obtain ⟨b,A,B,ha⟩ := Displacement.Posterior.costs Current.bounded_twist
  obtain ⟨ρ,c,hρ,hρ',h₀,hl⟩ := (hb.onClusters hν hp).lower_power hν hS hp (fun _ h => h.2)
  let r := max b k
  have hr : 2 ≤ r := ha.lower.trans (le_max_left _ _)
  have hr₀ : 0 < r := by omega
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr₀
  have hA : Costs r A B := ⟨hr,ha.pos,ha.exterior_pos,
    fun m hm => ha.inner m ((le_max_left _ _).trans hm),
    fun m hm => ha.outer m ((le_max_left _ _).trans hm)⟩
  let F : Observable := Unit.U ν 0
  let D := (c * Unit.p ν r)⁻¹
  have hU := Unit.p_pos hν r
  have hD : 0 < D := by unfold D; positivity
  let K := 1 + D * ‖Unit.U ν 0‖ + D * C * prediction F r
  have hP := prediction_nonneg F r
  have hK : 0 < K := by unfold K; positivity
  refine ⟨r,A,B,K,ρ,hA,hK,zero_lt_one.trans hρ,hρ'.trans (by norm_num),?_⟩
  intro n hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (hr₀.trans_le hn)
  have hN := Unit.p_pos hν n
  have hF : Local 1 F := heat_local ν
  refine ⟨((hF.mono (by omega : 1 ≤ r)).smul _).smul _,fun σ => ?_,fun s hs hs' => ?_⟩
  · have hu : ((r:ℝ)/n)^ρ * (Unit.p ν n)⁻¹ ≤ D := by
      rw [show D = c⁻¹ * (Unit.p ν r)⁻¹ by unfold D; rw [mul_inv],
        ← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ hN hU,le_inv_mul_iff₀ h₀,
        ← mul_assoc]
      exact hl r n hr₀ hn
    simp only [normalized,Pi.smul_apply,smul_eq_mul,abs_mul,abs_neg,
      abs_of_pos (inv_pos.mpr hN),abs_of_pos (by positivity : 0 < ((r:ℝ)/n)^ρ)]
    rw [← mul_assoc]
    exact (mul_le_mul hu ((Real.norm_eq_abs _).symm.le.trans
      ((Unit.U ν 0).norm_coe_le_norm σ)) (abs_nonneg _) hD.le).trans
        ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity)))
  · have h₁ := hf.scalar r s (le_max_right _ _) hs F (scalar ν)
      (hF.mono (by omega : 1 ≤ r/2)).depends (Bond.integral_U ν 0)
    have h₂ := rescale hν h₀ hr₀ hs hs' (hl s n (hr₀.trans_le hs) hs')
    have he : D * C * prediction F r ≤ K := le_add_of_nonneg_left (by positivity)
    rw [normalized,prediction_smul,prediction_smul,abs_neg,abs_of_pos (inv_pos.mpr hN),
      abs_of_pos (by positivity : 0 < ((r:ℝ)/n)^ρ)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (by positivity)).trans ?_
    calc
      _ = C * prediction F r * (Unit.p ν r)⁻¹ *
          (((r:ℝ)/n)^ρ * (Unit.p ν n)⁻¹ * Unit.p ν s) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h₂ (by positivity :
        0 ≤ C * prediction F r * (Unit.p ν r)⁻¹)).trans
        ((le_of_eq (by unfold D; rw [mul_inv]; ring)).trans
          (mul_le_mul_of_nonneg_right he (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Reverse
end
