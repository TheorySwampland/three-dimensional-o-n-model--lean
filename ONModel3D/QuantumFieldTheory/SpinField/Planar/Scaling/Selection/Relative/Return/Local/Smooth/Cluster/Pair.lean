module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Cluster.Contact
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Cluster.Step
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Cluster.Step
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Kernel.Symmetry

/-! Insert one more label close to a given label of a separated family.
The reading is a finite sum over the output coordinates of the pair, up to an
error in the ratio of the two distances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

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
open LocalTest (blend_comm blend_assoc blend_unit)

private theorem indices_slot (i : Fin (q+1)) :
    (indices (q+1)).Perm (i :: (indices q).map i.succAbove) := by
  have hu (n : ℕ) (j : Fin n) : j ∈ indices n := by simp [indices]
  have hn : (i :: (indices q).map i.succAbove).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_,Product.indices_nodup.map Fin.succAbove_right_injective⟩
    obtain ⟨j,_,hj⟩ := List.mem_map.mp h
    exact Fin.succAbove_ne i j hj
  refine (List.perm_ext_iff_of_nodup Product.indices_nodup hn).mpr fun j =>
    ⟨fun _ => ?_,fun _ => hu _ j⟩
  by_cases h : j = i
  · exact List.mem_cons.mpr (.inl h)
  · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq h
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨k,hu _ k,hk⟩))

private theorem grouped_slot (i : Fin (q+1)) (F : Fin (q+1) → Test) (Y : Fin (q+1) → Site) :
    groupedSeries s (indices (q+1)) F Y = blend (linear (S (Y i)) (F i))
      (groupedSeries s (indices q) (F ∘ i.succAbove) (Y ∘ i.succAbove)) := by
  rw [grouped_perm (indices_slot i),Product.groupedSeries_cons,Product.grouped_map]

theorem joint_pull (i : Fin (q+1)) (F : Fin (q+1) → Test) (Y : Fin (q+1) → Site) :
    joint a M F Y = joint a M (Fin.cons (F i) (F ∘ i.succAbove) : Fin (q+1) → Test)
      (Fin.cons (Y i) (Y ∘ i.succAbove)) := by
  rw [joint,joint,Product.observation,Product.observation,grouped_slot i F Y,indices_succ,
    Product.groupedSeries_cons,Product.grouped_map]
  rfl

theorem pair_group (f g : Test) (z : Site) :
    groupedSeries s (indices 2) ![f,g] ![0,z] = blend f (linear (S z) g) := by
  have h : indices 2 = [0,1] := rfl
  rw [h,Product.groupedSeries_cons,Product.groupedSeries_cons]
  change blend (linear (S 0) f) (blend (linear (S z) g) (embed (Meet.Restart.Layer.unitTest v.estimates))) = _
  have h₀ : linear (S 0) f = f := by
    rw [Meet.Restart.Layer.shiftMap_zero]
    exact Series.ext fun _ => rfl
  rw [h₀]
  exact congrArg (blend f) (blend_unit _ v.estimates)

private theorem joint_cons (n : ℕ) (g : Test) (F : Fin n → Test) (u : Site) (Y : Fin n → Site) :
    joint a M (Fin.cons g F : Fin (n+1) → Test) (Fin.cons u Y) =
      a.eval M (reading s.dynamics.Q (blend (linear (S u) g) (groupedSeries s (indices n) F Y))) := by
  rw [joint,Product.observation,indices_succ,Product.groupedSeries_cons,Product.grouped_map]
  rfl

theorem joint_insert (i : Fin (q+1)) (F : Fin (q+1) → Test) (Y : Fin (q+1) → Site)
    (g : Test) (z : Site) :
    joint a M (Fin.cons g F : Fin (q+1+1) → Test) (Fin.cons (Y i+z) Y) =
      joint a M (Fin.cons (groupedSeries s (indices 2) ![F i,g] ![0,z]) (F ∘ i.succAbove) :
        Fin (q+1) → Test) (Fin.cons (Y i) (Y ∘ i.succAbove)) := by
  rw [joint_cons,joint_cons,pair_group,grouped_slot i F Y,Pair.shift_blend,Product.shift_add_apply,← blend_assoc,
    blend_comm (linear (S (Y i+z)) g)]

theorem joint_update (i : Fin (q+1)) (F : Fin (q+1) → Test) (Y : Fin (q+1) → Site) (g : Test) :
    joint a M (Fin.cons g (F ∘ i.succAbove) : Fin (q+1) → Test)
        (Fin.cons (Y i) (Y ∘ i.succAbove)) = joint a M (Function.update F i g) Y := by
  rw [joint_pull a M i (Function.update F i g) Y,Function.update_self]
  congr 2
  funext j
  exact (Function.update_of_ne (Fin.succAbove_ne i j) _ _).symm

private theorem pair_sites (z : Site) : sites (pairSite z) = ![0,z] := by
  funext i
  fin_cases i
  · exact sites_pair_zero z
  · exact sites_pair_one z

/-- The finite sum over the output coordinates of a pair in one slot. -/
def pairSum (V : Spectrum s T) (P : Fin (q+1) → Label s) (W : Label s) (i : Fin (q+1))
    (n : ℕ) (z : Site) (Y : Fin (q+1) → Site) : B :=
  ∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e,
    output a M V j ![P i,W] n (pairSite z) *
      joint a M (batch (Function.update P i (columnLabel V e j)) n) Y

theorem pair_split (V : Spectrum s T) (P : Fin (q+1) → Label s) (W : Label s) (i : Fin (q+1))
    (n : ℕ) (z : Site) (Y : Fin (q+1) → Site) :
    joint a M (Fin.cons (W.input n) (batch P n) : Fin (q+1+1) → Test) (Fin.cons (Y i+z) Y) =
      joint a M (Fin.cons (V.high (groupedSeries s (indices 2) (batch ![P i,W] n) ![0,z]))
        (batch (P ∘ i.succAbove) n) : Fin (q+1) → Test) (Fin.cons (Y i) (Y ∘ i.succAbove)) +
      pairSum a M V P W i n z Y := by
  have hb : batch ![P i,W] n = ![batch P n i,W.input n] := by
    funext j
    fin_cases j <;> rfl
  rw [joint_insert,slot_split a M V,hb]
  congr 1
  rw [low_expansion a M V n,pairSum]
  refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
  refine congrArg₂ (·*·) ?_ ?_
  · unfold output localProduct
    rw [hb,pair_sites]
  · have hu : batch (Function.update P i (columnLabel V e j)) n =
        Function.update (batch P n) i ((columnLabel V e j).input n) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp only [batch,Function.update_self]
      · simp only [batch,Function.update_of_ne hk]
    rw [hu]
    exact joint_update a M i (batch P n) Y _

theorem pair_expansion (h : Available s) (P : Fin (q+1) → Label s) (W : Label s) (i : Fin (q+1))
    {K : ℝ} (hK : 0 ≤ K) (e A : ℕ) (L : Dual ℝ B) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ V : Spectrum s T, ∃ C ≥ (0:ℝ), ∃ N : ℕ, ∀ (n l n' : ℕ),
      l+N ≤ n' → n = n'+e → ∀ (Y : Fin (q+1) → Site) (z : Site),
      (∀ i, ‖Y i‖ ≤ K*b^n') → (∀ i j, i ≠ j → b^n' ≤ ‖Y i-Y j‖) →
      ‖z‖ ≤ K*b^l → (b^l ≤ ‖z‖ ∨ l = 0) →
      |L (joint a M (Fin.cons (W.input n) (batch P n) : Fin (q+1+1) → Test) (Fin.cons (Y i+z) Y)) -
        L (pairSum a M V P W i n z Y)| ≤ C*((b^A)⁻¹)^(n'-l) := by
  obtain ⟨T₁,h₁⟩ := high_small a M h (P ∘ i.succAbove) ![P i,W] hK e A L
  obtain ⟨T₂,h₂⟩ := contact_small a M h (P ∘ i.succAbove) ![P i,W] (K := K) e A L
  refine ⟨max T₁ T₂,fun T hT V => ?_⟩
  obtain ⟨C₁,hC₁,N₁,hc₁⟩ := h₁ T ((le_max_left ..).trans hT) V
  obtain ⟨C₂,hC₂,hc₂⟩ := h₂ T ((le_max_right ..).trans hT) V
  refine ⟨C₁+C₂,by positivity,N₁,fun n l n' hl hn Y z hY hY' hz hz' => ?_⟩
  let X : Fin (q+1) → Site := Fin.cons (Y i) (Y ∘ i.succAbove)
  have hX (j) : ‖X j‖ ≤ K*b^n' := by
    refine Fin.cases ?_ (fun j => ?_) j
    · exact hY i
    · exact hY _
  have hX' (j k) (hjk : j ≠ k) : b^n' ≤ ‖X j-X k‖ := by
    revert hjk
    refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun k => ?_) k
    · exact fun h => (h rfl).elim
    · exact fun _ => hY' _ _ (Fin.succAbove_ne i k).symm
    · exact fun _ => hY' _ _ (Fin.succAbove_ne i j)
    · exact fun h => hY' _ _ fun he => h (congrArg Fin.succ (Fin.succAbove_right_injective he))
  have hw {c : ℝ} (hc : 0 ≤ c) (hz : ‖z‖ ≤ c) (j : Fin 2) : ‖(![0,z] : Fin 2 → Site) j‖ ≤ c := by
    fin_cases j
    · change ‖(0:Site)‖ ≤ c
      rwa [norm_zero]
    · exact hz
  have hp : 0 ≤ ((b^A)⁻¹)^(n'-l) := by positivity
  rw [← map_sub,pair_split a M V,add_sub_cancel_right,add_mul]
  rcases hz' with hz' | rfl
  · refine (hc₁ n l n' hl hn X ![0,z] hX hX' (hw (by positivity) hz) ?_).trans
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
    have hc := hc₂ n n' hn X ![0,z] hX hX' (hw hK hz)
    rw [Nat.sub_zero] at hp ⊢
    exact hc.trans (le_add_of_nonneg_left (mul_nonneg hC₁ hp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
