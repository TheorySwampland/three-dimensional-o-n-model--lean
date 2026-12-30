module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Limit

/-! One matrix of slopes, given by the insertion near a single neutral label, serves the
near sums in all correlations. -/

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
open UniqueCFT.Rigidity.Profile (Vector Cutoff site)
open UniqueCFT.Rigidity.Ward (Order)
open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label columnLabel neutral insertionScale kernel Grid.point)

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}

/-- The near sums around the neutral labels settle to neutral rows with these coefficients. -/
def Slope (p : Projection z) (w : Letter.Period.Neutral s)
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)) (u : Fin r → Jet ℂ n)
    (χ : Vector → ℝ) (γ : Fin r → Fin r → Jet ℂ n) : Prop :=
  ∀ {T : ℝ} (V : Spectrum s T) (j : Band.EnergyIndex v T 3) (q : Fin r),
    Settles (fun k => nearJet a M (lower a M ψ) w u χ k (rowAt V j k) ((neutral p w q).input k))
      (∑ l, (lower a M ψ (V.entry a M j (w.centered l))).val * γ l q)

theorem exists_slope (hu : Moves a M w ψ u) (h : Available s) {ν : Collision.State}
    {S₀ : LatticeFamily} {f : RealTest} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ)
    (hs : Symmetric v χ) : ∃ γ, Slope p w ψ u χ γ :=
  neutral_limit p hu h hν hS hf hQ hχ hs

set_option maxHeartbeats 1200000 in
theorem near_slope (hu : Moves a M w ψ u) (h : Available s) {ν : Collision.State}
    {S₀ : LatticeFamily} {f : RealTest} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ)
    {γ : Fin r → Fin r → Jet ℂ n} (hγ : Slope p w ψ u χ γ) (P : Fin (q+1) → Label s)
    (l : Fin (q+1)) (i₀ : Fin r) (hP : P l = neutral p w i₀) (y : Fin (q+1) → Site)
    (hy : Function.Injective y) (t₀ : ℕ) {T : ℝ} (V : Spectrum s T) :
    ∃ t : ℝ → ℕ → Jet ℂ n, (∀ e ≠ 3, ∃ k, Order (b^(3-e)) k (t e)) ∧
      ∀ d ≥ t₀, Settles (fun k => ∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e,
          nearJet a M (lower a M ψ) w u χ k (rowAt V j (k+d)) ((P l).input (k+d)) *
            (lower a M ψ (bandValue V P l (k+d) (fun i => (width m)^(k+d-t₀) • y i) e j)).val)
        (∑ i, slotMatrix w ψ γ d i i₀ * (lower a M ψ (kernel a M
            (Function.update P l (neutral p w i)) (Grid.point (width m) t₀ (meshOf y)))).val +
          ∑ e ∈ (Band.levels v T).erase 3, t e d) := by
  let φ := lower a M ψ
  let Φ := Pair.jetRead a M φ
  let pt := Grid.point (width m) t₀ (meshOf y)
  let K (e : ℝ) (j : Band.EnergyIndex v T e) : Jet ℂ n :=
    (φ (kernel a M (Function.update P l (columnLabel V e j)) pt)).val
  choose Γ hΓ using fun (e : ℝ) (j : Band.EnergyIndex v T e) (i : Fin r) =>
    exists_near h hν hS hf hQ he hu V (neutral p w i) hχ j
  let t (e : ℝ) (d : ℕ) := ∑ j : Band.EnergyIndex v T e, (∑ j',
    (φ (rowTransfer (a := a) (M := M) V e d j j')).val * ∑ i,
      (φ (a.eval M (insertionScale w d i i₀))).val * Γ e j' i) * K e j
  have hb₀ := zero_lt_one.trans (Smooth.base_one v)
  refine ⟨t,fun e hne => ?_,fun d hd => ?_⟩
  · obtain ⟨k,hk⟩ := band_order (a := a) (M := M) (ψ := ψ) (w := w) V (Γ e) (K e) i₀
    refine ⟨k,?_⟩
    have hq : b^(3-e) = b^(-e)*b^(3:ℝ) := by rw [← Real.rpow_add hb₀]; congr 1; ring
    rw [hq]
    exact hk
  have hvalue (e : ℝ) (j : Band.EnergyIndex v T e) : Settles (fun k =>
      (φ (bandValue V P l (k+d) (fun i => (width m)^(k+d-t₀) • y i) e j)).val) (K e j) := by
    exact (deep_settles (a := a) (M := M) h (Function.update P l (columnLabel V e j)) hy hd).linear
      Φ.toLinearMap
  let Z (e : ℝ) (j : Band.EnergyIndex v T e) := ∑ j',
    (φ (rowTransfer (a := a) (M := M) V e d j j')).val * ∑ i,
      ((φ (a.eval M (insertionScale w d i i₀))).val * Γ e j' i +
        RealJet.dot n (ψ (a.eval M (insertionScale w d i i₀))) *
          (φ (V.entry a M j' ((neutral p w i).input 0))).val)
  have hnear (e : ℝ) (j : Band.EnergyIndex v T e) : Settles (fun k =>
      nearJet a M φ w u χ k (rowAt V j (k+d)) ((P l).input (k+d))) (Z e j) := by
    rw [hP]
    exact shift_limit p hu (V.inside.low V.cutoff) V hχ (hΓ e) d j i₀
  have hsum := Settles.sum (J := Band.levels v T) fun e _ => Settles.sum (J := univ)
    fun j (_ : j ∈ univ) => (hnear e j).mul (hvalue e j)
  have hother (e : ℝ) (hne : e ≠ 3) : ∑ j, Z e j * K e j = t e d := by
    refine sum_congr rfl fun j _ => congrArg (·*K e j) (sum_congr rfl fun j' _ =>
      congrArg (_*·) (sum_congr rfl fun i _ => ?_))
    rw [distinct_entry p V hne,map_zero]
    exact (congrArg (_+·) (mul_zero _)).trans (add_zero _)
  have hthree : ∑ j : Band.EnergyIndex v T 3, Z 3 j * K 3 j = ∑ i, slotMatrix w ψ γ d i i₀ *
      (φ (kernel a M (Function.update P l (neutral p w i)) pt)).val := by
    have hG (j) (i) : Γ 3 j i = ∑ l, (φ (V.entry a M j (w.centered l))).val * γ l i :=
      (hΓ 3 j i).unique (hγ V j i)
    have hZ (j : Band.EnergyIndex v T 3) : Z 3 j = ∑ i, Φ (V.entry a M j ((neutral p w i).input 0)) *
        slotMatrix w ψ γ d i i₀ := by
      simp only [Z,hG]
      exact neutral_transport p h V γ d j i₀
    have hK (i : Fin r) : (φ (kernel a M (Function.update P l (neutral p w i)) pt)).val =
        ∑ j : Band.EnergyIndex v T 3, Φ (V.entry a M j ((neutral p w i).input 0)) * K 3 j := by
      have h₁ := congrArg Φ (kernel_slot h P l V (neutral p w i) V.cutoff hy t₀)
      rw [map_sum] at h₁
      exact h₁.trans (sum_congr rfl fun j _ => map_mul _ _ _)
    simp only [hZ,hK,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hall : ∑ e ∈ Band.levels v T, ∑ j, Z e j * K e j =
      ∑ j : Band.EnergyIndex v T 3, Z 3 j * K 3 j + ∑ e ∈ (Band.levels v T).erase 3, t e d := by
    by_cases h₃ : (3:ℝ) ∈ Band.levels v T
    · rw [← add_sum_erase _ _ h₃]
      exact congrArg (_+·) (sum_congr rfl fun e he' => hother e (ne_of_mem_erase he'))
    · have h₄ : ∑ j : Band.EnergyIndex v T 3, Z 3 j * K 3 j = 0 :=
        sum_eq_zero fun j _ => (h₃ (Band.level_mem j)).elim
      rw [h₄,zero_add,erase_eq_of_notMem h₃]
      exact sum_congr rfl fun e he' => hother e fun h => h₃ (h ▸ he')
  rw [hall,hthree] at hsum
  exact hsum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
