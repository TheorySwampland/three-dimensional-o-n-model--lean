module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Leg.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Value

/-! Correlations with output columns in one slot and jet columns in the others. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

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

/-- A label inside its own layer expands in the columns of any spectrum. -/
theorem kernel_label (h : Available s) (P : Fin (q+1) → Label s) (i : Fin (q+1)) (V : Spectrum s T)
    (A₀ : Label s) (hA : A₀.energy ≤ T) {x : Region (q+1)} (hx : x ∈ separated (q+1)) :
    kernel a M (Function.update P i A₀) x = ∑ j : Band.EnergyIndex v T A₀.energy,
      V.entry a M j (A₀.input 0)*
        kernel a M (Function.update P i (columnLabel V A₀.energy j)) x := by
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,sub_eq_zero]
  refine tendsto_nhds_unique (Smooth.kernel_tendsto a M h (Function.update P i A₀) L hx) ?_
  have hs := tendsto_finsetSum (univ : Finset (Band.EnergyIndex v T A₀.energy)) fun j _ =>
    Smooth.kernel_tendsto a M h (Function.update P i (columnLabel V A₀.energy j))
      (L.comp (LinearMap.mulLeft ℝ (V.entry a M j (A₀.input 0)))) hx
  rw [map_sum]
  refine hs.congr fun n => ?_
  have hσ (y : B) : a.eval M ((Product.exists_section a M).choose y) = y :=
    (Product.exists_section a M).choose_spec y
  have h₁ := slot_linear P i n (Smooth.sites (Smooth.Grid.snap (width m) n x)) hσ
    (Smooth.label_expand a M h V A₀ hA n)
  change _ = L (Product.joint a M (Smooth.batch (Function.update P i A₀) n) _)
  rw [h₁,map_sum]
  rfl

variable {a M} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)

/-- One given label in one slot and neutral labels in the others. -/
def slotLabels (i : Fin q) (A₀ : Label s) (k : {k // k ≠ i} → Fin r) : Fin q → Label s :=
  fun l => if h : l = i then A₀ else neutral p w (k ⟨l,h⟩)

theorem slot_labels (i : Fin q) (A₀ : Label s) (k : Fin q → Fin r) :
    Function.update (fun l => neutral p w (k l)) i A₀ = slotLabels p w i A₀ fun l => k l := by
  funext l
  by_cases h : l = i
  · subst l
    rw [Function.update_self]
    simp only [slotLabels,↓reduceDIte]
  · rw [Function.update_of_ne h]
    simp only [slotLabels,h,↓reduceDIte]

/-- Rows of jets read in one slot, with columns in the other slots. -/
def slotRows (V : Spectrum s T) (e : ℝ) (x : Region q) (c : Fin q → Fin r → Jet ℂ n) (i : Fin q) :
    (Band.EnergyIndex v T e → Jet ℂ n) →L[ℝ] Jet ℂ n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g => ∑ k : {k // k ≠ i} → Fin r, (∏ l, c l.1 (k l))*∑ j, g j*
        (φ (kernel a M (slotLabels p w i (columnLabel V e j) k) x)).val
      map_add' := fun g h => by simp only [Pi.add_apply,add_mul,mul_add,sum_add_distrib]
      map_smul' := fun t g => by
        simp only [Pi.smul_apply,smul_mul_assoc,← smul_sum,mul_smul_comm,RingHom.id_apply] }

theorem slotRows_apply (V : Spectrum s T) (x : Region q) (c : Fin q → Fin r → Jet ℂ n) (i : Fin q)
    (g : Band.EnergyIndex v T e → Jet ℂ n) : slotRows p w φ V e x c i g =
      ∑ k : {k // k ≠ i} → Fin r, (∏ l, c l.1 (k l))*∑ j, g j*
        (φ (kernel a M (slotLabels p w i (columnLabel V e j) k) x)).val := rfl

/-- A sum over all choices of labels, with a table in one slot. -/
theorem slotRows_table (V : Spectrum s T) (x : Region q) (c : Fin q → Fin r → Jet ℂ n) (i : Fin q)
    (g : Fin r → Band.EnergyIndex v T e → Jet ℂ n) :
    ∑ k : Fin q → Fin r, (∏ l ∈ univ \ {i}, c l (k l))*∑ j, g (k i) j*
      (φ (kernel a M (Function.update (fun l => neutral p w (k l)) i (columnLabel V e j)) x)).val =
        slotRows p w φ V e x c i fun j => ∑ l, g l j := by
  rw [slotRows_apply]
  have h₁ : ∑ k : {k // k ≠ i} → Fin r, (∏ l, c l.1 (k l))*∑ j, (∑ l, g l j)*
      (φ (kernel a M (slotLabels p w i (columnLabel V e j) k) x)).val =
        ∑ y : Fin r × ({k // k ≠ i} → Fin r), (∏ l, c l.1 (y.2 l))*∑ j, g y.1 j*
          (φ (kernel a M (slotLabels p w i (columnLabel V e j) y.2) x)).val := by
    rw [Fintype.sum_prod_type,sum_comm]
    refine sum_congr rfl fun k _ => ?_
    change _ = ∑ y : Fin r, (∏ l, c l.1 (k l))*∑ j, g y j*_
    rw [← mul_sum,sum_comm]
    exact congrArg _ (sum_congr rfl fun j _ => sum_mul _ _ _)
  rw [h₁]
  refine Fintype.sum_equiv (Equiv.funSplitAt i (Fin r)) _ _ fun k => ?_
  have h₂ : ∏ l ∈ univ \ {i}, c l (k l) = ∏ l : {k // k ≠ i}, c l.1 (k l) := by
    refine prod_subtype _ (fun l => ?_) _
    rw [Finset.mem_sdiff,mem_singleton]
    exact and_iff_right (mem_univ l)
  rw [h₂]
  simp only [slot_labels]
  rfl

/-- Neutral rows at energy three read like the column itself. -/
theorem slotRows_neutral (h : Available s) (V : Spectrum s T) (hT : 3 ≤ T) {x : Region (q+1)}
    (hx : x ∈ separated (q+1)) (c : Fin (q+1) → Fin r → Jet ℂ n) (i : Fin (q+1)) (y : Fin r → Jet ℂ n) :
    slotRows p w φ V 3 x c i (fun j => ∑ l, (φ (V.entry a M j ((neutral p w l).input 0))).val*y l) =
      arcKernel a M p w φ (q+1) x (Function.update c i y) := by
  rw [← slotRows_table,arc_update]
  refine sum_congr rfl fun k _ => ?_
  have h₁ : Function.update (fun l => neutral p w (k l)) i (neutral p w (k i)) =
      fun l => neutral p w (k l) := Function.update_eq_self i _
  have h₂ : _ = ∑ j : Band.EnergyIndex v T 3, V.entry a M j ((neutral p w (k i)).input 0)*
      kernel a M (Function.update (fun l => neutral p w (k l)) i (columnLabel V 3 j)) x :=
    kernel_label a M h (fun l => neutral p w (k l)) i V (neutral p w (k i)) hT hx
  rw [h₁] at h₂
  have h₃ := congrArg (Pair.jetRead a M φ) h₂
  rw [map_sum] at h₃
  simp only [map_mul] at h₃
  change _ = _*Pair.jetRead a M φ (kernel a M (fun l => neutral p w (k l)) x)
  rw [h₃,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  change _*(Pair.jetRead a M φ _*_*Pair.jetRead a M φ _) = _
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
