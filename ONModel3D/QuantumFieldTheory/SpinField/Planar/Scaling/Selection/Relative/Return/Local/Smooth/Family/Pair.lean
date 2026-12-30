module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Family.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Cluster.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel

/-! Expand one slot of a product of labels over the output bands. The input of the
slot is an arbitrary test of bounded support, or a label together with a
family inserted at any smaller scale. -/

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

variable {q : ℕ} {T : ℝ}

open Product (indices groupedSeries representative joint)

/-- The output coordinates of one input, attached to the remaining labels. -/
def slotSum (V : Spectrum s T) (P : Fin (q+1) → Label s) (i : Fin (q+1)) (n : ℕ) (x : Test)
    (Y : Fin (q+1) → Site) : B :=
  ∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e, V.entry a M j (((posterior s)^n) x) *
    joint a M (Smooth.batch (Function.update P i (columnLabel V e j)) n) Y

theorem slot_sum (V : Spectrum s T) (P : Fin (q+1) → Label s) (i : Fin (q+1)) (n : ℕ) (x : Test)
    (Y : Fin (q+1) → Site) :
    joint a M (Function.update (Smooth.batch P n) i x) Y =
      joint a M (Fin.cons (V.high x) (Smooth.batch (P ∘ i.succAbove) n) : Fin (q+1) → Test)
        (Fin.cons (Y i) (Y ∘ i.succAbove)) + slotSum a M V P i n x Y := by
  rw [← joint_update,slot_split a M V]
  refine congrArg₂ (·+·) rfl ?_
  rw [low_expansion a M V n,slotSum]
  refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
  have hu : Smooth.batch (Function.update P i (columnLabel V e j)) n =
      Function.update (Smooth.batch P n) i ((columnLabel V e j).input n) := by
    funext k
    by_cases hk : k = i
    · subst k
      simp only [Smooth.batch,Function.update_self]
    · simp only [Smooth.batch,Function.update_of_ne hk]
  rw [hu,joint_update]

private theorem pulled {K c : ℝ} (i : Fin (q+1)) {Y : Fin (q+1) → Site} (h : ∀ i, ‖Y i‖ ≤ K)
    (h' : ∀ i j, i ≠ j → c ≤ ‖Y i-Y j‖) :
    let X : Fin (q+1) → Site := Fin.cons (Y i) (Y ∘ i.succAbove)
    (∀ j, ‖X j‖ ≤ K) ∧ ∀ j k, j ≠ k → c ≤ ‖X j-X k‖ := by
  intro X
  constructor
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact h i
    · exact h _
  · intro j k hjk
    revert hjk
    refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun k => ?_) k
    · exact fun h => (h rfl).elim
    · exact fun _ => h' _ _ (Fin.succAbove_ne i k).symm
    · exact fun _ => h' _ _ (Fin.succAbove_ne i j)
    · exact fun h => h' _ _ fun he => h (congrArg Fin.succ (Fin.succAbove_right_injective he))

theorem slot_expansion (h : Available s) (P : Fin (q+1) → Label s) (i : Fin (q+1))
    {K : ℝ} (e A : ℕ) (L : Dual ℝ B) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ V : Spectrum s T, ∃ k j : ℕ, 2 ≤ j ∧ ∃ C ≥ (0:ℝ), ∀ (n n' : ℕ),
      n = n'+e → ∀ Y : Fin (q+1) → Site, (∀ i, ‖Y i‖ ≤ K*b^n') →
      (∀ i j, i ≠ j → b^n' ≤ ‖Y i-Y j‖) → ∀ x : Test,
      |L (joint a M (Function.update (Smooth.batch P n) i x) Y) - L (slotSum a M V P i n x Y)| ≤
        C*((b^A)⁻¹)^n'*amount v M k j (representative a M x) := by
  obtain ⟨T₀,h₀⟩ := slot_small a M h (fun j => (P (i.succAbove j)).family a M h) (K := K) e A L
  refine ⟨T₀,fun T hT V => ?_⟩
  obtain ⟨k,j,hj,C,hC,h₁⟩ := h₀ T hT V
  refine ⟨k,j,hj,C,hC,fun n n' hn Y hY hY' x => ?_⟩
  obtain ⟨hX,hX'⟩ := pulled i hY hY'
  rw [← map_sub,slot_sum a M V,add_sub_cancel_right]
  exact h₁ n n' hn _ hX hX' x

theorem insert_expansion (h : Available s) (P : Fin (q+1) → Label s) (F : Family a M)
    (i : Fin (q+1)) {K : ℝ} (hK : 0 ≤ K) (e A : ℕ) (L : Dual ℝ B) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ V : Spectrum s T, ∃ C ≥ (0:ℝ), ∃ N : ℕ, ∀ (n l n' : ℕ),
      l+N ≤ n' → n = n'+e → ∀ (Y : Fin (q+1) → Site) (z : Site),
      (∀ i, ‖Y i‖ ≤ K*b^n') → (∀ i j, i ≠ j → b^n' ≤ ‖Y i-Y j‖) →
      ‖z‖ ≤ K*b^l → (b^l ≤ ‖z‖ ∨ l = 0) →
      |L (joint a M (Fin.cons (F.input n) (Smooth.batch P n) : Fin (q+1+1) → Test)
          (Fin.cons (Y i+z) Y)) - L (slotSum a M V P i n
            (blend ((P i).input n) (linear (S z) (F.input n))) Y)| ≤ C*((b^A)⁻¹)^(n'-l) := by
  let O := fun j => (P (i.succAbove j)).family a M h
  let C₀ : Fin 2 → Family a M := ![(P i).family a M h,F]
  obtain ⟨T₁,h₁⟩ := high_small a M h O C₀ hK e A L
  obtain ⟨T₂,h₂⟩ := contact_small a M h O C₀ (K := K) e A L
  refine ⟨max T₁ T₂,fun T hT V => ?_⟩
  obtain ⟨C₁,hC₁,N₁,hc₁⟩ := h₁ T ((le_max_left ..).trans hT) V
  obtain ⟨C₂,hC₂,hc₂⟩ := h₂ T ((le_max_right ..).trans hT) V
  refine ⟨C₁+C₂,by positivity,N₁,fun n l n' hl hn Y z hY hY' hz hz' => ?_⟩
  obtain ⟨hX,hX'⟩ := pulled i hY hY'
  have hw {c : ℝ} (hc : 0 ≤ c) (hz : ‖z‖ ≤ c) (j : Fin 2) : ‖(![0,z] : Fin 2 → Site) j‖ ≤ c := by
    fin_cases j
    · change ‖(0:Site)‖ ≤ c
      rwa [norm_zero]
    · exact hz
  have hp : 0 ≤ ((b^A)⁻¹)^(n'-l) := by positivity
  have hbatch : batch C₀ n = ![(P i).input n,F.input n] := by
    funext j
    fin_cases j <;> rfl
  have hs : joint a M (Fin.cons (F.input n) (Smooth.batch P n) : Fin (q+1+1) → Test)
      (Fin.cons (Y i+z) Y) = joint a M (Function.update (Smooth.batch P n) i
        (blend ((P i).input n) (linear (S z) (F.input n)))) Y := by
    rw [joint_insert,← joint_update,pair_group]
    rfl
  rw [hs,← map_sub,slot_sum a M V,add_sub_cancel_right,add_mul,← pair_group]
  change |L (joint a M (Fin.cons (V.high _) (batch O n)) _)| ≤ _
  rw [← hbatch]
  rcases hz' with hz' | rfl
  · refine (hc₁ n l n' hl (by omega) (by omega) _ ![0,z] hX hX' (hw (by positivity) hz) ?_).trans
      (le_add_of_nonneg_right (mul_nonneg hC₂ hp))
    intro j k hjk
    fin_cases j <;> fin_cases k
    · exact (hjk rfl).elim
    · change b^l ≤ ‖(0:Site)-z‖
      rwa [zero_sub,norm_neg]
    · change b^l ≤ ‖z-(0:Site)‖
      rwa [sub_zero]
    · exact (hjk rfl).elim
  · rw [pow_zero,mul_one] at hz
    have hc := hc₂ n n' hn _ ![0,z] hX hX' (hw hK hz)
    rw [Nat.sub_zero] at hp ⊢
    exact hc.trans (le_add_of_nonneg_left (mul_nonneg hC₁ hp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Family
end
