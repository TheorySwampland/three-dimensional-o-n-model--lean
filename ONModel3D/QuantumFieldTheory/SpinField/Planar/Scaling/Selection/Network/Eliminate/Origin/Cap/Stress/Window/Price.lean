module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The inverse cube of each final packing radius pays for the corresponding
stress probe at every sufficiently small point-splitting scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (Measured axialUnit)
open Planar.Stress.Fixed (Observable)
open Planar.Stress (position)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ R A K : ℝ} {m : Mesh ν F p Q R} {X : ℕ → Observable}
    {U : Ultrafilter ℕ} {Λ : Table →ₗ[ℝ] ℝ} {n : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Planar.Stress.Fixed (prediction)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Equator.Rigid (normalizedKernel)
open Thermal.Exclusion.Delete.Exterior hiding position
open Thermal.Exclusion.Delete.Exterior.Shell (Slots Valid)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready)
open Packing (sites)

variable {u : Slots} {B M κ δ ρ t : ℝ} {Y : ℕ → Observable}
    {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table}

def Loaded (m : Mesh ν F p Q R) (X Y : ℕ → Observable) (u : Slots) (B : ℝ) : Prop :=
  ∀ᶠ k in atTop, ∃ w : Motion.Front (sites u).card (m.radius k) (X k),
    w.inside (128*m.radius k) ∧ Motion.Prices (sites u) B
      (fun i : Fin (sites u).card => prediction (w.read i.succ) (w.radius i.succ)) ∧
    w.total = Y k

theorem loaded_of_order (m : Mesh ν F p Q R) (X Y : ℕ → Observable) (u : Slots)
    (e : Fin n ≃ ↥(sites u)) (h : ∀ᶠ k in atTop, ∃ w : Motion.Front n (m.radius k) (X k),
      w.inside (128*m.radius k) ∧ (∀ i : Fin n, prediction (w.read i.succ) (w.radius i.succ) ≤
        B * Packing.weight (Packing.radius (sites u) (e i).val)) ∧ w.total = Y k) :
    Loaded m X Y u B := by
  have he : n = (sites u).card := by simpa using Fintype.card_congr e
  subst n
  filter_upwards [h] with k h₁
  obtain ⟨w,h₂,h₃,h₄⟩ := h₁
  exact ⟨w,h₂,⟨e,h₃⟩,h₄⟩

theorem Loaded.input (hl : Loaded m X Y u B) (hR : 0 < R) (hA : 0 ≤ A) (hX : Input m X A)
    (hB : 0 ≤ B) : ∃ D : ℝ, 0 ≤ D ∧ Input (enlarge m) Y D := by
  obtain ⟨C,hC,hc⟩ := Planar.Stress.Fixed.Construction.WallGate.cost_inner Current.bounded_twist
  have h₁ : Motion.WallCost C := hc
  refine ⟨Packing.density (C*B) u * (C*A),
    mul_nonneg (Packing.density_nonneg (mul_nonneg hC.le hB) _) (mul_nonneg hC.le hA),?_,?_,?_⟩
  · filter_upwards [hl] with k hk
    obtain ⟨w,_,_,hw⟩ := hk
    rw [← hw]
    exact w.bounded
  · filter_upwards [hl] with k hk
    obtain ⟨w,hi,_,hw⟩ := hk
    rw [← hw]
    exact w.support hi
  · filter_upwards [hl,hX.price,m.positive hR] with k hk hx hp
    obtain ⟨w,hi,hb,hw⟩ := hk
    rw [← hw]
    exact Cap.price w hC h₁ (show 2 ≤ 128*m.radius k by omega) hi hA hx hb

def probes (Δ : ℝ) (W : Fin 3 → Fin 3 → Table) (R : ℝ) (u : Slots) (ρ t e : ℝ) : Table :=
  ∏ j : Fin u.length, place (centre R u ρ t j) ((R^3) • seed Δ W e (.inr (u.get j).2))

def budget (M : ℝ) := M * 64^3 + 1

theorem budget_pos (hM : 0 < M) : 0 < budget M := by
  unfold budget
  positivity

theorem budget_bound (hR : 0 < R) (M : ℝ) (j : Fin u.length) :
    |R ^ 3| * (M / (extent R u j)^(3:ℝ)) <
      budget M * Packing.weight (Packing.radius (sites u) (point u j)) := by
  have hp := Packing.radius_pos (sites u) (point u j)
  rw [abs_of_pos (by positivity), Real.rpow_ofNat, budget, Packing.weight,add_mul,one_mul]
  refine lt_of_eq_of_lt ?_ (lt_add_of_pos_right _ (by positivity))
  unfold extent
  field_simp

theorem probes_loaded (h : Templates hν F p s T W κ M δ) (hR : 0 < R)
    (hX : Input m X A) (hr : Ready ρ t) (hu : Valid u) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, Loaded m X
      (fun k => X k * m.read hν (probes Δ W R u ρ t e) k) u (budget M) := by
  have hs : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ j : Fin u.length, 2*e < extent R u j := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos (extent_pos hR j))] with e he
    linarith only [he.2]
  filter_upwards [hs,self_mem_nhdsWithin] with e he he₀
  let Z (j : Fin u.length) := (R^3) • seed Δ W e (.inr (u.get j).2)
  have ha : Apart R (centre R u ρ t) (extent R u) Z :=
    ⟨extent_pos hR,fun j => Submodule.smul_mem _ _
      (scaled_ball h (u.get j).2.1 (u.get j).2.2 he₀ (he j)),
      centre_apart hR hr hu,centre_far hR hr hu⟩
  refine loaded_of_order m X _ u (order hu) ?_
  exact load hν hR hX ha (centre_inside hR hr hu)
    (fun j => (h.price _ _ e he₀ _ (he j)).smul (R^3)) (budget_bound hR M)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window
end
