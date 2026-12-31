module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Slice

/-! The joint response is the measured Euler derivative at
all dyadic widths. Apply the single-table law separately to
the two components of each column. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Module Filter
open Letter.Period Letter.Period.Magnetic
open Direction (width width_le width_lt width_pos Representative)
open Print (scaled)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open scoped Topology

variable {κ τ : Type} {F : Frame κ} {H : Frame τ} {o : F.Tables} {p : H.Tables}
    {r : ℕ} {ρ K β : ℝ} {w : Wide} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Response (Fin r → ℝ) (cost F H) (cost_nonneg F H) (measurable_cost F H)
      (base F H o p) 0 w.val ρ K) (hw : 0 < w.val)
    {P : Space F H → (Fin r → ℝ) →L[ℝ] E} {J : (Fin r → ℝ) ≃L[ℝ] E}
    (e : Basis (Fin r) ℝ E) (hβ : 0 < β) (hb : β ≤ 1)
    (hp : AnalyticAt ℝ P (base F H o p (w.val*β)))
    (hj : P (base F H o p (w.val*β)) = J.toContinuousLinearMap)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [Nonempty τ]
    {σ₁ σ₂ : Type} [Fintype σ₁] [MeasurableSpace σ₁] [DiscreteMeasurableSpace σ₁]
    [Fintype σ₂] [MeasurableSpace σ₂] [DiscreteMeasurableSpace σ₂]
    {N : Tuning κ} {U : Tuning τ} {V W : Family → ℝ}
    (s : F.Solvable σ₁ N r o V) (t : H.Solvable σ₂ U r p W)
    {C : Space F H → (Fin r → ℝ) →L[ℝ] Fin r → ℝ}

local notation "d" => Letter.Period.Magnetic.insertion (R.rescale hw) e hβ hb hp hj

open UniqueCFT.Rigidity.Arc (QuotientRing RealJet)
open Letter.Period.Magnetic.Germ (specialize)
open Measured (euler)
open Separated (along speed)
open Change (array)
open scoped Matrix

variable {M : ℕ} {Z I : Fin r → MvPowerSeries (Fin r) ℝ}
    {X Y : Family → MvPowerSeries (Fin r) ℝ}
    {A B : Matrix (Fin r) (Fin r) (Separated.Quotient Z M)}

set_option maxHeartbeats 3500000 in
theorem action (z : Representative d)
    (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (ht : ∀ k i, z.value Z M k (Table.eval i) =
      reduce Z M (Sum.elim (scaled F X (band w hβ hb k).val) (scaled H Y (band w hβ hb k).val) i))
    (hs : w.val ≤ 1/10) (hR : R.map = Joint.field s t w C)
    (hA : Bare s Z I X M A) (hB : Bare t Z I Y M B)
    (hC : AnalyticAt ℝ (C ∘ widen F H (w.val*β) w.val ∘ z.table 0) 0)
    (he : ∀ n (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n),
      let L := backward e J (P ∘ z.table 0)
      let T := C ∘ widen F H (w.val*β) w.val ∘ z.table 0
      let v := fun i => euler n (specialize ψ (I i))
      (along hn ψ).mapMatrix (array Z M L) *ᵥ speed ψ = (along hn ψ).mapMatrix A *ᵥ v ∧
      (along hn ψ).mapMatrix (array Z M (fun y => (T y).comp (L y))) *ᵥ speed ψ =
        (along hn ψ).mapMatrix B *ᵥ v) :
    z.Motion Table.eval Z M := by
  intro k n hn ψ i
  let u := band w hβ hb (k+1)
  let v := band w hβ hb k
  have h₁ := band_pos hw hβ hb (k+1)
  have h₂ := band_lt hw hβ hb k
  have h₃ : v.val ≤ 1/10 := (band_le hβ hb k).trans ((mul_le_of_le_one_right hw.le hb).trans hs)
  have hl := z.center (k+1)
  change z.table (k+1) 0 = base F H o p u.val at hl
  have h₀ := z.center 0
  rw [insertion_zero] at h₀
  have hd := backward_analytic e (hp.comp_of_eq (z.analytic 0) h₀)
    (show (P ∘ z.table 0) 0 = J.toContinuousLinearMap by rw [Function.comp_apply,h₀,hj])
  have ht' := components (x := z.table (k+1)) (X := X) (Y := Y) (u := u.val) (Z := Z) (M := M)
    (fun i => ht (k+1) i)
  have hc := column R hw e hβ hb hp hj s t z hR k
  have hy := congrArg (along hn ψ) (ht k i)
  rw [z.along_value] at hy
  rw [hy]
  cases i with
  | inl i =>
    have hu : (left ∘ z.table (k+1)) 0 = F.slice o u.width := by
      rw [Function.comp_apply,hl,base,left_pair]
      rfl
    have hstep := hA.motion (η := u) (β := v) (x := left ∘ z.table (k+1)) hz h₁ h₂ h₃ ((left.analyticAt _).comp (z.analytic _)) hu ht'.1 i hn ψ
      hd (he n hn ψ).1 (f := fun j => Table.eval (.inl i : F.Tone ⊕ H.Tone) ∘ z.velocity k j)
      (fun j => (hc j).mono fun y h => congrArg (Table.eval (.inl i : F.Tone ⊕ H.Tone)) h)
    simp only [Sum.elim_inl]
    exact hstep
  | inr i =>
    have hu : (right ∘ z.table (k+1)) 0 = H.slice p u.width := by
      rw [Function.comp_apply,hl,base,right_pair]
      rfl
    have hstep := hB.motion (η := u) (β := v) (x := right ∘ z.table (k+1)) hz h₁ h₂ h₃ ((right.analyticAt _).comp (z.analytic _)) hu ht'.2 i hn ψ
      (Chart.analytic_comp hC hd) (he n hn ψ).2
      (f := fun j => Table.eval (.inr i : F.Tone ⊕ H.Tone) ∘ z.velocity k j)
      (fun j => (hc j).mono fun y h => congrArg (Table.eval (.inr i : F.Tone ⊕ H.Tone)) h)
    simp only [Sum.elim_inr]
    exact hstep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc
