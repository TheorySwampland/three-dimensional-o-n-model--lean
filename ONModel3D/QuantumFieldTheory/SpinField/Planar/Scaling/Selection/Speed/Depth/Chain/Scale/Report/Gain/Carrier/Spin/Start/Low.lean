module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The removed functions as letter vectors, linear in the coefficient. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet
open Meet.Reading (Hilbert)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : ProbabilityMeasure Ω} {m s n : ℕ} {K : Channel (width m) B} {c : Law B}
    {β : Group3 →* Equiv.Perm B} {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)}
    {q : ℕ → Letters B} {κ δ C η : ℝ} {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E}
    {𝒱 : ℕ → Set (Ω → B → ℝ)}

theorem Stage.exists_low (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱)
    (hadd : ∀ i x y, low i (x+y) = fun σ => low i x σ+low i y σ)
    (hsmul : ∀ i (a : ℝ) x, low i (a • x) = fun σ => a*low i x σ) :
    ∃ Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i), Λ 0 = 0 ∧ ∀ i < n, ∀ x, Reads (reader (P (i+1))) ν (Λ (i+1) x)
      (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0 := by
  have hz : ∀ b : B, IsBoundedObservable fun _ : Ω => (0:ℝ) := fun _ => .of_continuous continuous_const
  have hone (i : ℕ) : ∃ L : E →ₗ[ℝ] Hilbert (q (i+1)), i < n → ∀ x,
      Reads (reader (P (i+1))) ν (L x) (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0 := by
    by_cases hi : i < n
    swap
    · exact ⟨0,fun h' => (hi h').elim⟩
    have hr := h.course.removal i hi
    let X (x : E) := spread (grid (width (ℓ i)) m) (low i x)
    have hb (x : E) : Bounded (A := B) (X x) fun _ _ => 0 := ⟨spread_bounded _ (hr.bounded x),hz⟩
    have hs (x : E) : DependsOn (X x) (box (3*ℓ (i+1)+1) : Set Site) := by
      intro σ τ e
      refine congrArg ((_:ℝ)⁻¹*·) (sum_congr rfl fun v hv => ?_)
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      refine shift_dependsOn (hr.support x) (width (ℓ i) • y) fun z hz' => e z (grid_cube hy ?_ hz')
      rw [h.grow]
      unfold combine
      rw [Nat.mul_comm (width (ℓ i)) m]
      omega
    have hs' (b : B) : DependsOn (fun _ : Ω => (0:ℝ)) (box (ℓ (i+1)) : Set Site) := fun _ _ _ => rfl
    have hrep := h.reported (i+1)
    have hC (x : E) := (source_centered (P := P (i+1)) hrep.positive hrep.floor (hb x) (hs x) hs').toLocal
    have hval (x : E) (w : Site → B) (σ : Ω) :
        source (P (i+1)) (X x) (fun _ _ => 0) w σ = X x σ := by
      unfold source
      rw [zero_div,add_zero]
    refine ⟨{
      toFun x := hrep.vector (source (P (i+1)) (X x) fun _ _ => 0)
      map_add' x y := ?_
      map_smul' a x := ?_ },fun _ x => vector_reads hrep (hb x) (fun _ => sum_const_zero) (hs x) hs'⟩
    · rw [← hrep.vector_add (hC x) (hC y)]
      refine congrArg hrep.vector (funext fun w => funext fun σ => ?_)
      rw [hval,hval,hval]
      change spread _ (low i (x+y)) σ = spread _ (low i x) σ+spread _ (low i y) σ
      rw [hadd]
      unfold spread
      rw [sum_add_distrib,mul_add]
    · rw [RingHom.id_apply,← hrep.vector_mul (hC x) a]
      refine congrArg hrep.vector (funext fun w => funext fun σ => ?_)
      rw [hval,hval]
      change spread _ (low i (a • x)) σ = a*spread _ (low i x) σ
      rw [hsmul]
      unfold spread
      rw [← mul_sum]
      ring
  choose L hL using hone
  exact ⟨fun j => match j with
    | 0 => 0
    | i+1 => L i,rfl,fun i hi x => hL i hi x⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
