module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Order

/-! The near sum around one neutral mark at a fixed cutoff radius. In the limit of
the lattice it is one matrix acting on the neutral labels, up to bands with a
growth rate different from one in the cutoff exponent. -/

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

variable {a M} {T e : ℝ} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)} (hu : Moves a M w ψ u)

local notation "β" => ((width m:ℝ)^(3:ℝ))

omit hu in
private theorem band_order (V : Spectrum s T) (Γ : Band.EnergyIndex v T e → Fin r → Jet ℂ n)
    (x : Band.EnergyIndex v T e → Jet ℂ n) (i₀ : Fin r) :
    ∃ k, Order (b^(-e)*β) k (fun d => ∑ j, (∑ j',
      (lower a M ψ (rowTransfer (a := a) (M := M) V e d j j')).val * ∑ i,
        (lower a M ψ (a.eval M (insertionScale w d i i₀))).val * Γ j' i) * x j) := by
  let Φ := Pair.jetRead a M (lower a M ψ)
  have hr (f : R) : Jet.constant ℂ n (Φ (a.eval M f)) = ((constantCoeff f:ℝ):ℂ) := by
    change Jet.constant ℂ n (lower a M ψ (a.eval M f)).val = _
    rw [Letter.Period.constant_project a.experiment.zero,Pair.residue_eval]
  let f : R →+* Jet ℂ n := (Φ.toRingHom).comp (a.eval M).toRingHom
  let A : Matrix (Band.EnergyIndex v T e) (Band.EnergyIndex v T e) (Jet ℂ n) :=
    f.mapMatrix (V.layer e).increment
  let D : Matrix (Fin r) (Fin r) (Jet ℂ n) := f.mapMatrix (Smooth.insertionCorrection w-1)
  have hA (i j) : Jet.constant ℂ n (A i j) = 0 := by
    refine (hr _).trans ?_
    rw [(V.layer e).zero,Complex.ofReal_zero]
  have hD (i j) : Jet.constant ℂ n (D i j) = 0 := by
    refine (hr _).trans ?_
    have h : constantCoeff.mapMatrix (Smooth.insertionCorrection w-1) = 0 := by
      rw [map_sub,Smooth.insertion_correction_zero,map_one,sub_self]
    have h' : constantCoeff ((Smooth.insertionCorrection w-1) i j) = 0 := congrFun (congrFun h i) j
    rw [h',Complex.ofReal_zero]
  let θ : Matrix (Band.EnergyIndex v T e) (Fin r) (Jet ℂ n) →ₗ[ℝ] Jet ℂ n :=
    { toFun := fun Y => ∑ j, Y j i₀ * x j
      map_add' := fun Y Z => by simp only [Matrix.add_apply,add_mul,sum_add_distrib]
      map_smul' := fun c Y => by
        simp only [Matrix.smul_apply,smul_mul_assoc,smul_sum,RingHom.id_apply] }
  obtain ⟨k,hk⟩ := transport_order (α := b^(-e)) (δ := β) hA hD θ (Matrix.of Γ)
  refine ⟨k,?_⟩
  convert hk using 2 with d
  have h₁ (j j') : (lower a M ψ (rowTransfer (a := a) (M := M) V e d j j')).val =
      ((b^(-e) • (1+A))^d) j j' := by
    have hU : f.mapMatrix (V.layer e).unipotent = 1+A := by
      rw [Band.Frame.unipotent,map_add,map_one]
    have hp : Φ.toRingHom.mapMatrix (((a.eval M).toRingHom.mapMatrix (V.layer e).unipotent)^d) =
        (1+A)^d := by
      rw [map_pow,← hU]
      rfl
    change Φ (((b^(-e))^d) • (((a.eval M).toRingHom.mapMatrix (V.layer e).unipotent)^d) j j') = _
    rw [map_smul,smul_pow,Matrix.smul_apply,← hp]
    rfl
  have h₂ (i) : (lower a M ψ (a.eval M (insertionScale w d i i₀))).val = ((β • (1+D))^d) i i₀ := by
    have hK : f.mapMatrix (Smooth.insertionCorrection w) = 1+D := by
      rw [show D = f.mapMatrix (Smooth.insertionCorrection w)-1 by dsimp only [D]; rw [map_sub,map_one],
        add_sub_cancel]
    have hp : f.mapMatrix (Smooth.insertionCorrection w^d) = (1+D)^d := by rw [map_pow,hK]
    have hq : a.eval M (C (β^d)) = algebraMap ℝ B (β^d) := (a.eval M).commutes _
    have hs : a.eval M (insertionScale w d i i₀) =
        (β^d) • a.eval M ((Smooth.insertionCorrection w^d) i i₀) := by
      rw [insertionScale,map_mul,hq,← Algebra.smul_def]
    change Φ (a.eval M (insertionScale w d i i₀)) = _
    rw [hs,map_smul,smul_pow,Matrix.smul_apply,← hp]
    rfl
  change _ = ∑ j, (((b^(-e) • (1+A))^d*Matrix.of Γ*(β • (1+D))^d :
    Matrix (Band.EnergyIndex v T e) (Fin r) (Jet ℂ n)) j i₀) * x j
  refine sum_congr rfl fun j _ => congrArg (·*x j) ?_
  simp only [h₁,h₂]
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  refine sum_congr rfl fun j' _ => congrArg (_*·) ?_
  rw [Matrix.mul_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- Outside energy three the neutral labels have no reading. -/
private theorem distinct_entry (V : Spectrum s T) (h : e ≠ 3) (j : Band.EnergyIndex v T e) (i : Fin r) :
    V.entry a M j ((neutral p w i).input 0) = 0 :=
  Smooth.entry_distinct a M V (neutral p w i) h j 0

omit hu in
private theorem deep_settles (h : Available s) (P : Fin (q+1) → Label s) {y : Fin (q+1) → Site}
    (hy : Function.Injective y) {t₀ d : ℕ} (hd : t₀ ≤ d) : Settles (fun k => Product.joint a M
      (Smooth.batch P (k+d)) (fun i => (width m)^(k+d-t₀) • y i))
      (kernel a M P (Grid.point (width m) t₀ (meshOf y))) := by
  let G (N : ℕ) : B := Product.joint a M (Smooth.batch P N) (fun i => (width m)^(N-t₀) • y i)
  have h₁ : Settles (fun k => G (k+t₀)) (kernel a M P (Grid.point (width m) t₀ (meshOf y))) := by
    have h₂ := grid_settles (a := a) (M := M) h P hy t₀
    simpa only [G,Nat.add_sub_cancel] using h₂
  have h₂ := h₁.shift (d-t₀)
  have h₃ (k : ℕ) : k+(d-t₀)+t₀ = k+d := by omega
  simpa only [h₃] using h₂

include hu

set_option maxHeartbeats 1200000 in
theorem near_limit (h : Available s) {ν : Collision.State} {S₀ : LatticeFamily} {f : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : f ≠ 0)
    (hQ : Q ∈ clusterLaws ν S₀ f) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ) (hs : Symmetric v χ) :
    ∃ γ : Fin r → Fin r → Jet ℂ n, ∀ (P : Fin (q+1) → Label s) (l : Fin (q+1)) (i₀ : Fin r),
      P l = neutral p w i₀ → ∀ y : Fin (q+1) → Site, Function.Injective y → ∀ (t₀ : ℕ) {T : ℝ}
      (V : Spectrum s T), ∃ t : ℝ → ℕ → Jet ℂ n, (∀ e ≠ 3, ∃ k, Order (b^(3-e)) k (t e)) ∧
        ∀ d ≥ t₀, Settles (fun k => ∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e,
            nearJet a M (lower a M ψ) w u χ k (rowAt V j (k+d)) ((P l).input (k+d)) *
              (lower a M ψ (bandValue V P l (k+d) (fun i => (width m)^(k+d-t₀) • y i) e j)).val)
          (∑ i, slotMatrix w ψ γ d i i₀ * (lower a M ψ (kernel a M
              (Function.update P l (neutral p w i)) (Grid.point (width m) t₀ (meshOf y)))).val +
            ∑ e ∈ (Band.levels v T).erase 3, t e d) := by
  obtain ⟨γ,hγ⟩ := neutral_limit p hu h hν hS hf hQ hχ hs
  refine ⟨γ,fun P l i₀ hP y hy t₀ T V => ?_⟩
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
