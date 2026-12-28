module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Cluster.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Cluster.Spin
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Separation.Power
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Control

/-!
# Decay of one distant spin against a compact separated group

The isolated spin has zero expectation. Use its full scaling exponent
at a fixed fraction of the separation and the centered prediction gain
for the other insertions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading

open Filter MeasureTheory
open Critical NonGaussian Scaling QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {m k : ℕ} {ι E : Type} {ρ : E → ι} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {l : Fin m → Fin 2}
    {x y : E} {a : Fin m → Space} {Δ : ℝ}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

namespace Cluster

variable {α : Type} {L : Filter α} {f : α → Config 2 m} {v : Config 2 m}
    {g : α → Space} {d D R : ℝ}

theorem room (hf : Tendsto f L (𝓝 v)) (hv : Function.Injective v) :
    ∃ d R : ℝ, 0 < d ∧ 8*d < R ∧ ∀ᶠ t in L,
      (∀ i, ‖f t i‖ < R/2) ∧ Spaced (f t) d := by
  obtain ⟨d,hd,hs⟩ := Infinity.separate hv
  obtain ⟨B,hB⟩ := Finite.exists_le fun i => ‖v i‖
  let R := 8*d + 2*|B| + 1
  refine ⟨d,R,hd,by unfold R; linarith [abs_nonneg B],Eventually.and ?_ ?_⟩
  · refine eventually_all.mpr fun i =>
      (tendsto_pi_nhds.mp hf i).norm.eventually_lt_const ?_
    unfold R
    linarith [hB i, le_abs_self B]
  have ha : ∀ᶠ t in L, ∀ i j, i ≠ j → 10*(d+d) < dist (f t i) (f t j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hij =>
      ((tendsto_pi_nhds.mp hf i).dist (tendsto_pi_nhds.mp hf j)).eventually_const_lt (hs hij)
  exact ha.mono fun _ h => fun _ _ hij => h _ _ hij

theorem far_distance {x : Space} (hx : 2 < dist x (basis 2)) :
    10*(dist x (basis 2)/100 + dist x (basis 2)/100) < ‖x.ofLp‖ := by
  have hc := comparison x.ofLp 0
  rw [show point x.ofLp = x from rfl, show point 0 = 0 from rfl, dist_zero_right,
    dist_zero_right] at hc
  have he := dist_triangle x 0 (basis 2)
  rw [dist_zero_right,dist_zero_left,Tier.basis_unit] at he
  linarith

theorem far_power (hD : 0 < D) (hR : 0 < R) (A B C Δ : ℝ) :
    A * Real.sqrt (R/(D/100)) * B * (C * (D/100)^(-Δ))^1 =
      (A * Real.sqrt (100*R) * B * C * (100:ℝ)^Δ) * D^(-(Δ + 1/2)) := by
  rw [show R/(D/100) = (100*R)/D by field_simp, Real.sqrt_div (by positivity), pow_one,
    Real.div_rpow hD.le (by norm_num : (0:ℝ) ≤ 100), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 100),
    div_inv_eq_mul, neg_add, Real.rpow_add hD, Real.rpow_neg hD.le (1/2),
    ← Real.sqrt_eq_rpow]
  ring

theorem far_word (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    {b : Fin m → ι} (hb : ∀ i, ∃ p, (Y (b i)).Degree p)
    (hf : Tendsto f L (𝓝 v)) (hv : Function.Injective v)
    (hg : Tendsto (fun t => dist (g t) (basis 2)) L atTop) (c : Fin 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in L,
      |H (m+1) (Fin.cons (σ c) b) (Fin.cons (g t).ofLp (f t))| ≤
        B * dist (g t) (basis 2) ^ (-(Δ + 1/2)) := by
  obtain ⟨d,R,hd,hr,hs⟩ := room hf hv
  obtain ⟨A,hA,ha⟩ := estimate hν ht hn hH m 1
  obtain ⟨B,hB,hh⟩ := fixed_price ht hn hb hd
  obtain ⟨C,hC,hc⟩ := spin_price hν hS h ht hn hσ
  have hR : 0 < R := by linarith
  refine ⟨A * Real.sqrt (100*R) * B * C * (100:ℝ)^Δ, by positivity, ?_⟩
  filter_upwards [hs, hg.eventually_gt_atTop 2, hg.eventually_gt_atTop (1000*R)]
    with t ⟨hv',hi⟩ hfar hsize
  let D := dist (g t) (basis 2)
  have hD : 0 < D := zero_lt_two.trans hfar
  have he := ha (w := ![(g t).ofLp]) 0 hd (by positivity : 0 < D/100) hr
    (by unfold D; linarith : 10*R < D/100)
    (fun i => by rw [dist_zero_right]; exact hv' i)
    (fun i => by fin_cases i; rw [dist_zero_right]; exact far_distance hfar)
    hi (fun i j hij => (hij (Subsingleton.elim i j)).elim) hh (hc ![c] _ (by positivity))
  rw [covariance, one_zero hν hS h hn hH hσ, zero_mul, sub_zero,
    Fin.append_left_eq_cons, Fin.append_left_eq_cons, Tower.Charge.Magnetic.reading_cast H] at he
  exact he.trans_eq (far_power hD hR A B C Δ)

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading
end
