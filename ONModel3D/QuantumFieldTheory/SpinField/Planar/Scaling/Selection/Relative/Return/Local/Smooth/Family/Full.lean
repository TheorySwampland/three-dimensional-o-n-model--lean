module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Family.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Cluster.Descent
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Cluster.Step
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Cluster.Descent

/-! Carry a whole cluster of families down to its own scale while the distant
families move along ready paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Family

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {k p q : ℕ} {T : ℝ}

open Product (indices groupedSeries pathInput representative stage defect joint)

theorem full_descent (h : Available s) (O : Fin p → Family a M) (P : Fin q → Family a M)
    {K : ℝ} (hK : 0 ≤ K) (D e A : ℕ) (L : Dual ℝ B) :
    ∃ C ≥ (0:ℝ), ∃ N : ℕ, ∀ (n l n' : ℕ), l+N ≤ n' → l ≤ n → n ≤ n'+e →
      ∀ (X : Fin (p+1) → Site) (w : Fin q → Site) (c : Site), c ∈ box (radius m n') →
      (∀ i, ‖X i‖ ≤ K*b^n') → (∀ i j, i ≠ j → b^n' ≤ ‖X i-X j‖) →
      (∀ i, ‖w i‖ ≤ K*b^l) → (∀ i j, i ≠ j → b^l ≤ ‖w i-w j‖) →
      (∀ i, Band.Path.Ready m D (X i+c) n') → (∀ i, Band.Path.Ready m D (w i+(X 0+c)) l) →
      let F : Fin (p+1) → Test := Fin.cons (groupedSeries s (indices q) (batch P n) w) (batch O n)
      |L (joint a M F X) - L (stage a M (indices (p+1)) F X c l)| ≤ C*((b^A)⁻¹)^(n'-l) := by
  have hb := base_one v
  have hb₂ : (2:ℝ) ≤ b := v.wide.le
  have hb₀ := zero_lt_one.trans hb
  let G := clusterGrowth O+clusterGrowth P
  let θ := (b^(G+(A+1)))⁻¹
  have hθ : 0 < θ := by positivity
  let ρ := (b^(A+1))⁻¹
  have hρ : 0 ≤ ρ := by positivity
  have hρ₂ : ρ ≤ 1/2 := by
    rw [one_div]
    exact inv_anti₀ two_pos (hb₂.trans (le_self_pow₀ hb.le (Nat.succ_ne_zero A)))
  have hρA : ρ ≤ (b^A)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hb.le (Nat.le_succ A))
  have hGθ : b^G*θ = ρ := by
    change b^G*(b^(G+(A+1)))⁻¹ = (b^(A+1))⁻¹
    rw [pow_add b G (A+1),mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  obtain ⟨C₁,hC₁,N₁,h₁⟩ := cluster_step a M h O P hK D L hθ
  refine ⟨C₁*(b^G)^(e+1)*2,by positivity,N₁+1,fun n l n' hl hln hn X w c hc hX hX' hw hw' hr hrw => ?_⟩
  intro F
  have hstep (t : ℕ) (ht : t < l) :
      |L (stage a M (indices (p+1)) F X c t) - L (stage a M (indices (p+1)) F X c (t+1))| ≤
        C₁*(b^G)^(e+1)*ρ^(n'-(t+1)) := by
    have hs : L (stage a M (indices (p+1)) F X c t) - L (stage a M (indices (p+1)) F X c (t+1)) =
        L (defect a M (fun i => pathInput a M (X i+c) t (F i)) (Band.Path.placed m c (t+1) X)) := by
      rw [← map_sub,Product.stage_step]
      rfl
    rw [hs]
    refine (h₁ n l n' t ht (by omega) hln X w c hc hX hX' hw hw' hr hrw).trans ?_
    have hpow : (b^G)^(n-t)*θ^(n'-(t+1)) ≤ (b^G)^(e+1)*ρ^(n'-(t+1)) := by
      rw [← hGθ,mul_pow,← mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ hb.le) (by omega))
        (by positivity)
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow hC₁
  have h₀ : joint a M F X = stage a M (indices (p+1)) F X c 0 :=
    (Product.stage_zero a M (indices (p+1)) F X c).symm
  rw [h₀,← sum_range_sub' (fun t => L (stage a M (indices (p+1)) F X c t))]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun t ht =>
    hstep t (mem_range.mp ht)).trans ?_)
  rw [← mul_sum,mul_assoc (C₁*(b^G)^(e+1))]
  refine mul_le_mul_of_nonneg_left ((geometric_tail hρ hρ₂ l n' (by omega)).trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hρA _) two_pos.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Family
end
