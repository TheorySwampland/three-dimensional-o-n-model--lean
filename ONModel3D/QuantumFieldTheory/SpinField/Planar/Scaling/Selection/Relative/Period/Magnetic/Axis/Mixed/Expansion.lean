module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Row
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Jet

/-! Uniform local expansion of the new neutral insertion against a mixed word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed

open Selection.Return.Local Selection.Return.Local.Response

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



open UniqueCFT.Rigidity.Arc (RealJet)

attribute [local instance] jetGroup jetSpace

open UniqueCFT.Rigidity.Profile (Vector place extend)
open UniqueCFT.Rigidity.Ward (pairAt nearby extendSlots LocalExpansion TripleExpansion)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label Region separated positions columnLabel neutral kernel outputKernel)

variable {a M} {q : ℕ} {T e : ℝ} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)


variable (W : (Fin r ⊕ Fin 2) → Label s)

def outputRow (V : Spectrum s T) (e : ℝ) (z : Vector) (y : (Fin r ⊕ Fin 2) → Jet ℂ n)
    (j : Band.EnergyIndex v T e) : Jet ℂ n :=
  ∑ l, y l * legJet p w ψ u V j (W l) z

private def valueMap (c : Fin q → (Fin r ⊕ Fin 2) → Jet ℂ n) (k : Fin q → (Fin r ⊕ Fin 2))
    (l : Fin r) : QuotientRing (Fin r) a.drift M →ₗ[ℝ] Jet ℂ n :=
  (LinearMap.mulLeft ℝ ((∏ i, c i (k i))*u l)).comp (Pair.jetRead a M (lower a M ψ)).toLinearMap

theorem output_sum
    (V : Spectrum s T) (c : Fin (q+1) → (Fin r ⊕ Fin 2) → Jet ℂ n) (i : Fin (q+1)) (x : Region (q+1)) (z : Vector) :
    ∑ k : Fin (q+1) → (Fin r ⊕ Fin 2), ∑ l, (∏ i, c i (k i))*u l*(lower a M ψ (pairExpansion a M V
      (fun i => W (k i)) (Smooth.neutral p w l) i x z)).val =
        ∑ e ∈ Band.levels v T, rows W (lower a M ψ) V e x c i (outputRow p w ψ u W V e z (c i)) := by
  let Φ := Pair.jetRead a M (lower a M ψ)
  have h₁ (e : ℝ) := (rows_table W (lower a M ψ) V x c i
    fun l (j : Band.EnergyIndex v T e) => c i l*legJet p w ψ u V j (W l) z)
  have h₂ : ∑ e ∈ Band.levels v T, rows W (lower a M ψ) V e x c i (outputRow p w ψ u W V e z (c i)) =
      ∑ e ∈ Band.levels v T, ∑ k : Fin (q+1) → (Fin r ⊕ Fin 2), (∏ l ∈ univ \ {i}, c l (k l))*
        ∑ j : Band.EnergyIndex v T e, (c i (k i)*legJet p w ψ u V j (W (k i)) z)*
          (lower a M ψ (Smooth.kernel a M (Function.update (fun l => W (k l)) i
            (columnLabel V e j)) x)).val := sum_congr rfl fun e _ => (h₁ e).symm
  rw [h₂,sum_comm (s := Band.levels v T)]
  refine sum_congr rfl fun k _ => ?_
  have h₃ : ∏ l, c l (k l) = c i (k i)*∏ l ∈ univ \ {i}, c l (k l) := by
    rw [← mul_prod_erase univ (fun l => c l (k l)) (mem_univ i),← sdiff_singleton_eq_erase]
  change ∑ l, (∏ i, c i (k i))*u l*Φ (∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e, _) = _
  simp only [map_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [legJet,mul_sum,sum_mul,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [h₃,map_mul]
  change c i (k i)*_*u l*(Φ _*Φ _) = _*(c i (k i)*(u l*Φ _)*Φ _)
  ring


variable (hW : ∀ j, W (.inl j) = Smooth.neutral p w j)
include hW

set_option maxHeartbeats 900000 in
theorem expansion (h : Available s)
    (c : Fin (q+1) → (Fin r ⊕ Fin 2) → Jet ℂ n) (i : Fin (q+1)) {K : Set (Region (q+1))}
    (hK : IsCompact K) (hd : K ⊆ separated (q+1)) : ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ V : Spectrum s T,
      ∃ ε > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ x ∈ K, ∀ z : Vector, 0 < ‖z‖ → ‖z‖ < ε →
        ‖nearby (incoming a M W (lower a M ψ) (q+1)) (pad r n u) c i x z-
          ∑ e ∈ Band.levels v T, rows W (lower a M ψ) V e x c i (outputRow p w ψ u W V e z (c i))‖ ≤ C := by
  let _ := Letter.Scalar.finite_ring a.drift M
  let b₁ := finBasis ℝ B
  let P (k : Fin (q+1) → (Fin r ⊕ Fin 2)) (i : Fin (q+1)) := W (k i)
  choose T₁ hT₁ using fun (y : (Fin (q+1) → (Fin r ⊕ Fin 2)) × Fin r × Fin (finrank ℝ B)) =>
    kernel_expansion a M h (P y.1) (Smooth.neutral p w y.2.1) i (b₁.coord y.2.2) hK hd
  obtain ⟨T₀,hT₀⟩ := (Set.finite_range T₁).bddAbove
  refine ⟨T₀,fun T hT V => ?_⟩
  choose ε hε C hC hb using fun y => hT₁ y T ((hT₀ (Set.mem_range_self y)).trans hT) V
  obtain ⟨ε₀,hε₀,hε'⟩ := common_lower hε
  let F (k : Fin (q+1) → (Fin r ⊕ Fin 2)) (l : Fin r) := valueMap ψ u c k l
  refine ⟨ε₀,hε₀,∑ k, ∑ l, ∑ j, C (k,l,j)*‖F k l (b₁ j)‖,sum_nonneg fun k _ => sum_nonneg fun l _ =>
    sum_nonneg fun j _ => mul_nonneg (hC _) (norm_nonneg _),fun x hx z hz hzε => ?_⟩
  have he : nearby (incoming a M W (lower a M ψ) (q+1)) (pad r n u) c i x z =
      ∑ k : Fin (q+1) → (Fin r ⊕ Fin 2), ∑ l, (∏ i, c i (k i))*u l*
        (lower a M ψ (Smooth.kernel a M (Fin.cons (Smooth.neutral p w l) (P k)) (front (positions x i+z) x))).val :=
    sum_insert p W hW (lower a M ψ) c u x (positions x i+z)
  rw [he,← output_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  let y := Smooth.kernel a M (Fin.cons (Smooth.neutral p w l) (P k)) (front (positions x i+z) x)-
    pairExpansion a M V (P k) (Smooth.neutral p w l) i x z
  have hy : F k l y = _ := map_sub (F k l) _ _
  refine (congrArg norm hy.symm).le.trans ((basis_bound b₁ (F k l) y).trans (sum_le_sum fun j _ => ?_))
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h₁ := (hb (k,l,j) x hx z hz (hzε.trans_le (hε' _))).2
  rwa [← map_sub] at h₁


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed
end
