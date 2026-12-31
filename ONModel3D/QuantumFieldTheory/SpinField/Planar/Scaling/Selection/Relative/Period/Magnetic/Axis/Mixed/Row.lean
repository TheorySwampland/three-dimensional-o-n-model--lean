module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Local

/-! Read a collision in an arbitrary slot, allowing either sector in the other slots. -/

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

open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label Region separated columnLabel neutral kernel)

variable {q : ℕ} {T e : ℝ}


variable {a M} {n : ℕ} (W : (Fin r ⊕ Fin 2) → Label s)
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
/-- One given label in one slot and mixed labels in the others. -/
def atSlot (i : Fin q) (A₀ : Label s) (k : {k // k ≠ i} → (Fin r ⊕ Fin 2)) : Fin q → Label s :=
  fun l => if h : l = i then A₀ else W (k ⟨l,h⟩)

theorem at_slot (i : Fin q) (A₀ : Label s) (k : Fin q → (Fin r ⊕ Fin 2)) :
    Function.update (fun l => W (k l)) i A₀ = atSlot W i A₀ fun l => k l := by
  funext l
  by_cases h : l = i
  · subst l
    rw [Function.update_self]
    simp only [atSlot,↓reduceDIte]
  · rw [Function.update_of_ne h]
    simp only [atSlot,h,↓reduceDIte]

/-- Rows of jets read in one slot, with columns in the other slots. -/
def rows (V : Spectrum s T) (e : ℝ) (x : Region q) (c : Fin q → (Fin r ⊕ Fin 2) → Jet ℂ n) (i : Fin q) :
    (Band.EnergyIndex v T e → Jet ℂ n) →L[ℝ] Jet ℂ n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g => ∑ k : {k // k ≠ i} → (Fin r ⊕ Fin 2), (∏ l, c l.1 (k l))*∑ j, g j*
        (φ (Smooth.kernel a M (atSlot W i (columnLabel V e j) k) x)).val
      map_add' := fun g h => by simp only [Pi.add_apply,add_mul,mul_add,sum_add_distrib]
      map_smul' := fun t g => by
        simp only [Pi.smul_apply,smul_mul_assoc,← smul_sum,mul_smul_comm,RingHom.id_apply] }

theorem rows_apply (V : Spectrum s T) (x : Region q) (c : Fin q → (Fin r ⊕ Fin 2) → Jet ℂ n) (i : Fin q)
    (g : Band.EnergyIndex v T e → Jet ℂ n) : rows W φ V e x c i g =
      ∑ k : {k // k ≠ i} → (Fin r ⊕ Fin 2), (∏ l, c l.1 (k l))*∑ j, g j*
        (φ (Smooth.kernel a M (atSlot W i (columnLabel V e j) k) x)).val := rfl

/-- A sum over all choices of labels, with a table in one slot. -/
theorem rows_table (V : Spectrum s T) (x : Region q) (c : Fin q → (Fin r ⊕ Fin 2) → Jet ℂ n) (i : Fin q)
    (g : (Fin r ⊕ Fin 2) → Band.EnergyIndex v T e → Jet ℂ n) :
    ∑ k : Fin q → (Fin r ⊕ Fin 2), (∏ l ∈ univ \ {i}, c l (k l))*∑ j, g (k i) j*
      (φ (Smooth.kernel a M (Function.update (fun l => W (k l)) i (columnLabel V e j)) x)).val =
        rows W φ V e x c i fun j => ∑ l, g l j := by
  rw [rows_apply]
  have h₁ : ∑ k : {k // k ≠ i} → (Fin r ⊕ Fin 2), (∏ l, c l.1 (k l))*∑ j, (∑ l, g l j)*
      (φ (Smooth.kernel a M (atSlot W i (columnLabel V e j) k) x)).val =
        ∑ y : (Fin r ⊕ Fin 2) × ({k // k ≠ i} → (Fin r ⊕ Fin 2)), (∏ l, c l.1 (y.2 l))*∑ j, g y.1 j*
          (φ (Smooth.kernel a M (atSlot W i (columnLabel V e j) y.2) x)).val := by
    rw [Fintype.sum_prod_type,sum_comm]
    refine sum_congr rfl fun k _ => ?_
    change _ = ∑ y : (Fin r ⊕ Fin 2), (∏ l, c l.1 (k l))*∑ j, g y j*_
    rw [← mul_sum,sum_comm]
    exact congrArg _ (sum_congr rfl fun j _ => sum_mul _ _ _)
  rw [h₁]
  refine Fintype.sum_equiv (Equiv.funSplitAt i ((Fin r ⊕ Fin 2))) _ _ fun k => ?_
  have h₂ : ∏ l ∈ univ \ {i}, c l (k l) = ∏ l : {k // k ≠ i}, c l.1 (k l) := by
    refine prod_subtype _ (fun l => ?_) _
    rw [Finset.mem_sdiff,mem_singleton]
    exact and_iff_right (mem_univ l)
  rw [h₂]
  simp only [at_slot]
  rfl


theorem rows_congr (V : Spectrum s T) (x : Region q)
    {c c' : Fin q → (Fin r ⊕ Fin 2) → Jet ℂ n} (i : Fin q) (hc : ∀ l, l ≠ i → c l = c' l) :
    rows W φ V e x c i = rows W φ V e x c' i := by
  refine ContinuousLinearMap.ext fun g => ?_
  rw [rows_apply,rows_apply]
  exact sum_congr rfl fun k _ => congrArg (·*_) (prod_congr rfl fun l _ => by rw [hc l.1 l.2])

theorem rows_supported (h : Available s) (V : Spectrum s T) (he : e ≤ T) {x : Region (q+1)}
    (hx : x ∈ separated (q+1)) (c : Fin (q+1) → (Fin r ⊕ Fin 2) → Jet ℂ n) (i : Fin (q+1))
    (y : (Fin r ⊕ Fin 2) → Jet ℂ n) (hy : ∀ l, y l ≠ 0 → (W l).energy = e) :
    rows W φ V e x c i (fun j => ∑ l, (φ (V.entry a M j ((W l).input 0))).val*y l) =
      mixed a M W φ (q+1) x (Function.update c i y) := by
  rw [← rows_table,update]
  refine sum_congr rfl fun k _ => ?_
  by_cases hz : y (k i) = 0
  · simp only [hz,mul_zero,zero_mul,sum_const_zero]
  obtain rfl := hy _ hz
  have h₁ : Function.update (fun l => W (k l)) i (W (k i)) =
      fun l => W (k l) := Function.update_eq_self i _
  have h₂ := kernel_label a M h (fun l => W (k l)) i V (W (k i)) he hx
  rw [h₁] at h₂
  have h₃ := congrArg (Pair.jetRead a M φ) h₂
  rw [map_sum] at h₃
  simp only [map_mul] at h₃
  change _ = _*Pair.jetRead a M φ (Smooth.kernel a M (fun l => W (k l)) x)
  rw [h₃,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  change _*(Pair.jetRead a M φ _*_*Pair.jetRead a M φ _) = _
  ring

theorem rows_pad (h : Available s) (V : Spectrum s T) (he : (3 : ℝ) ≤ T) {x : Region (q+1)}
    (hx : x ∈ separated (q+1)) (c : Fin (q+1) → (Fin r ⊕ Fin 2) → Jet ℂ n) (i : Fin (q+1))
    (hW : ∀ l, (W (.inl l)).energy = 3) (y : Fin r → Jet ℂ n) :
    rows W φ V 3 x c i (fun j => ∑ l, (φ (V.entry a M j ((W (.inl l)).input 0))).val*y l) =
      mixed a M W φ (q+1) x (Function.update c i (pad r n y)) := by
  rw [← rows_supported W φ h V he hx c i (pad r n y) (by
    rintro (l|l) hl
    · exact hW l
    · exact (hl rfl).elim)]
  have h₁ (l : Fin 2) : pad r n y (.inr l) = 0 := rfl
  simp only [Fintype.sum_sum_type,h₁,mul_zero,sum_const_zero,add_zero]
  rfl

theorem rows_spin (h : Available s) (V : Spectrum s T) (he : Δ ≤ T) {x : Region (q+1)}
    (hx : x ∈ separated (q+1)) (c : Fin (q+1) → (Fin r ⊕ Fin 2) → Jet ℂ n) (i : Fin (q+1))
    (hW : ∀ l, (W (.inr l)).energy = Δ) (y : Fin 2 → Jet ℂ n) :
    rows W φ V Δ x c i (fun j => ∑ l, (φ (V.entry a M j ((W (.inr l)).input 0))).val*y l) =
      mixed a M W φ (q+1) x (Function.update c i (spin r n y)) := by
  rw [← rows_supported W φ h V he hx c i (spin r n y) (by
    rintro (l|l) hl
    · exact (hl rfl).elim
    · exact hW l)]
  have h₁ (l : Fin r) : spin r n y (.inl l) = 0 := rfl
  simp only [Fintype.sum_sum_type,h₁,mul_zero,sum_const_zero,zero_add]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed
end
